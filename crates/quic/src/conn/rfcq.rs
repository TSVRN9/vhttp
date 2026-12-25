//! The connection's wire trace and the refusals tied to it (docs/design/rfcq-verus.md, C8): `on_datagram` closes the
//! connection only for a reason stated over `wire::rfcq`'s quantities, which read what was sent, never the
//! connection's own counters.

use super::*;
// Spec-only names: erased in a plain build.
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use wire::rfcq::*;

verus! {

/// The packet number space of a packet kind (RFC 9000 §12.3).
pub open spec fn rfc_space(k: PacketKind) -> RfcSpace {
    match k {
        PacketKind::Initial => RfcSpace::Initial,
        PacketKind::Handshake => RfcSpace::Handshake,
        PacketKind::OneRtt => RfcSpace::Application,
    }
}

/// The packets of the logged datagrams, in order. The log is what `poll_transmit` returned, by its contract.
pub open spec fn wire_sent(log: Seq<SpecOutDatagram>) -> Seq<RfcSent>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        wire_sent(log.drop_last()) + log.last().packets.map_values(|p: SpecOutPacket| RfcSent { space: rfc_space(p.kind), pn: p.pn })
    }
}

/// The wire trace of a connection whose log is `log`.
pub open spec fn wire_trace(log: Seq<SpecOutDatagram>) -> RfcTrace {
    RfcTrace { sent: wire_sent(log) }
}

/// Frame `f` of a packet of kind `k` may close the connection with `c`, when the connection has sent `log`. A frame that
/// is never refused has `false`; an arm that is `true` has no RFC rule here yet (docs/design/rfcq-verus.md, the ladder).
pub open spec fn frame_refused(log: Seq<SpecOutDatagram>, k: PacketKind, f: SpecFrame, c: u64) -> bool {
    match f {
        SpecFrame::Ack(a) => rfc_ack_refused(wire_trace(log), rfc_space(k), a.largest, c),
        SpecFrame::Padding | SpecFrame::Ping | SpecFrame::PathResponse(_) | SpecFrame::ConnectionClose { .. } => false,
        SpecFrame::HandshakeDone => false,
        SpecFrame::ResetStream { .. } | SpecFrame::StopSending { .. } | SpecFrame::Crypto { .. } => true,
        SpecFrame::Stream { .. } | SpecFrame::MaxData(_) | SpecFrame::MaxStreamData { .. } => true,
        SpecFrame::MaxStreams { .. } | SpecFrame::DataBlocked(_) | SpecFrame::StreamDataBlocked { .. } => true,
        SpecFrame::StreamsBlocked { .. } | SpecFrame::NewConnectionId { .. } => true,
        SpecFrame::RetireConnectionId(_) | SpecFrame::PathChallenge(_) => true,
    }
}

/// Some frame of `p` may close the connection with `c`.
#[verifier::opaque]
pub open spec fn packet_refused(log: Seq<SpecOutDatagram>, p: SpecPlain, c: u64) -> bool {
    exists|j: int| 0 <= j < p.frames.len() && frame_refused(log, p.kind, #[trigger] p.frames[j], c)
}

/// A received datagram may close the connection with `c`: a packet of it does, or `c` is the error the packet pipeline
/// reports with it (`err`).
#[verifier::opaque]
pub open spec fn datagram_refused(log: Seq<SpecOutDatagram>, ps: Seq<SpecPlain>, err: Option<u64>, c: u64) -> bool {
    err == Some(c) || exists|i: int| 0 <= i < ps.len() && packet_refused(log, #[trigger] ps[i], c)
}

pub proof fn lemma_packet_refused(log: Seq<SpecOutDatagram>, p: SpecPlain, j: int, c: u64)
    requires
        0 <= j < p.frames.len(),
        frame_refused(log, p.kind, p.frames[j], c),
    ensures
        packet_refused(log, p, c),
{
    reveal(packet_refused);
}

pub proof fn lemma_datagram_refused(log: Seq<SpecOutDatagram>, ps: Seq<SpecPlain>, err: Option<u64>, i: int, c: u64)
    requires
        err == Some(c) || (0 <= i < ps.len() && packet_refused(log, ps[i], c)),
    ensures
        datagram_refused(log, ps, err, c),
{
    reveal(datagram_refused);
}

/// The pipeline's error joins the packets' reasons.
pub proof fn lemma_datagram_refused_err(log: Seq<SpecOutDatagram>, ps: Seq<SpecPlain>, err: Option<u64>, c: u64)
    requires
        datagram_refused(log, ps, None, c),
    ensures
        datagram_refused(log, ps, err, c),
{
    reveal(datagram_refused);
}

/// The error code the packet pipeline hands over with a datagram.
pub open spec fn error_code(e: Option<(u64, PlainPacket)>) -> Option<u64> {
    match e {
        Some((c, _)) => Some(c),
        None => None,
    }
}

/// `error_code` on the view.
pub open spec fn error_code_v(e: Option<(u64, SpecPlain)>) -> Option<u64> {
    match e {
        Some((c, _)) => Some(c),
        None => None,
    }
}

/// The Destination Connection ID every packet of a datagram must have: its first packet's (RFC 9000 §12.2), which is
/// the packet in error (`h`) when none was opened before it.
pub open spec fn first_dcid(ps: Seq<SpecPlain>, h: SpecPlain) -> Seq<u8> {
    if ps.len() > 0 {
        ps[0].dcid
    } else {
        h.dcid
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11.1
//# Errors that result in the connection being unusable, such as an
//# obvious violation of protocol semantics or corruption of state that
//# affects an entire connection, MUST be signaled using a
//# CONNECTION_CLOSE frame (Section 19.19).
/// Rule 6, the detection half: a datagram that carried a packet in error leaves the connection open only if that packet
/// is one to discard: another destination, a path there is no room for, or a packet the gate refuses (`v_gate_spec`). With
/// `conn_close_refused`, the connection closed with the error's code, or a packet before it ended the connection.
pub open spec fn conn_error_ends(new: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>) -> bool {
    error matches Some((_, h)) ==> new.v_phase_spec() is Open ==> !(h.dcid == first_dcid(ps, h) && !super::no_room(new, path)
        && new.v_gate_spec(path, len, h))
}

/// `ConnApi::on_datagram`'s refusal clause (C8): a datagram that closes an open connection closes it with a transport
/// error, for a reason in the RFC's quantities (`datagram_refused`) over what the connection has sent.
pub open spec fn conn_close_refused(old: SpecConn, new: SpecConn, ps: Seq<SpecPlain>, err: Option<u64>) -> bool {
    old.v_phase_spec() is Open && new.v_phase_spec() is Closing ==> (new.v_close_spec() matches Some((app, c, why)) && !app
        && why == Seq::<u8>::empty() && datagram_refused(old.v_out_log(), ps, err, c))
}

/// `on_datagram_b`'s clause on the view.
pub(super) proof fn lemma_close_refused(o: Connection, n: Connection, ps: Seq<SpecPlain>, err: Option<u64>)
    requires
        o.phase_spec() is Open && n.phase_spec() is Closing ==> (n.close_spec() matches Some((app, c, why)) && !app
            && why == Seq::<u8>::empty() && datagram_refused(o.out_log(), ps, err, c)),
    ensures
        conn_close_refused(o.view_spec(), n.view_spec(), ps, err),
{
    super::bridge::lemma_bridge_phase_spec();
    super::bridge::lemma_bridge_close_spec();
    super::bridge::lemma_bridge_closes();
    super::bridge::lemma_bridge_out_log();
}

/// `error_ends` on the view.
pub(super) proof fn lemma_error_ends(n: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, PlainPacket)>)
    requires
        n.error_ends(path, len, ps, error),
    ensures
        conn_error_ends(n.view_spec(), path, len, ps, crate::protect::error_view(error)),
{
    super::bridge::lemma_bridge_phase_spec();
    super::bridge::lemma_bridge_has_path();
    super::bridge::lemma_bridge_gate_spec();
}

impl Connection {
    /// `no_room` on the connection.
    pub open(super) spec fn path_shut(&self, path: PathId) -> bool {
        !self.paths.has(path) && (self.paths.ids().len() >= crate::path::MAX_PATHS || !self.paths.fresh_id(path))
    }

    pub(super) proof fn lemma_path_shut(&self, path: PathId)
        ensures
            super::no_room(self.view_spec(), path) == self.path_shut(path),
    {
        super::bridge::lemma_bridge_has_path();
    }

    /// `conn_error_ends` on the connection.
    pub open(super) spec fn error_ends(&self, path: PathId, len: usize, ps: Seq<SpecPlain>, error: Option<(u64, PlainPacket)>) -> bool {
        error matches Some((_, h)) ==> self.phase_spec() is Open ==> !(h@.dcid == first_dcid(ps, h@) && !self.path_shut(path)
            && self.gate_spec(path, len, &h))
    }

    /// After a frame, packet or their helper returned `r`: if the connection is closing, `r` is the error it closed
    /// with. (A CRYPTO or stream-layer frame's error closes at once; the others' close is `on_counted_one_b`'s.)
    pub(super) open(super) spec fn close_carried(&self, r: Result<(), u64>) -> bool {
        self.phase_spec() is Closing ==> (r matches Err(c) && (self.close_spec() matches Some((app, c2, why)) && !app && c2 == c
            && why == Seq::<u8>::empty()))
    }
}

/// Packet `i`'s number is among its kind's.
pub(crate) proof fn lemma_packets_pns_has(ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        packets_pns(ps, ps[i].kind).contains(ps[i].pn),
    decreases ps.len(),
{
    let k = ps[i].kind;
    let d = packets_pns(ps.drop_last(), k);
    if i == ps.len() - 1 {
        assert(d.push(ps[i].pn).last() == ps[i].pn);
    } else {
        lemma_packets_pns_has(ps.drop_last(), i);
        let x = choose|x: int| 0 <= x < d.len() && d[x] == ps[i].pn;
        assert(packets_pns(ps, k)[x] == ps[i].pn);
    }
}

/// A packet number of space `k` on the wire trace is one of the log's.
proof fn lemma_wire_sent_pns(log: Seq<SpecOutDatagram>, k: PacketKind, pn: u64)
    requires
        rfc_was_sent(wire_trace(log), rfc_space(k), pn),
    ensures
        log_pns(log, k).contains(pn),
    decreases log.len(),
{
    let e = RfcSent { space: rfc_space(k), pn };
    let w = wire_sent(log);
    let x = choose|x: int| 0 <= x < w.len() && w[x] == e;
    let w0 = wire_sent(log.drop_last());
    let l0 = log_pns(log.drop_last(), k);
    let ps = log.last().packets;
    let l1 = packets_pns(ps, k);
    if x < w0.len() {
        assert(w0[x] == e);
        lemma_wire_sent_pns(log.drop_last(), k, pn);
        let y = choose|y: int| 0 <= y < l0.len() && l0[y] == pn;
        assert((l0 + l1)[y] == pn);
    } else {
        let i = x - w0.len();
        assert(ps[i].kind == k && ps[i].pn == pn);
        lemma_packets_pns_has(ps, i);
        let y = choose|y: int| 0 <= y < l1.len() && l1[y] == pn;
        assert((l0 + l1)[l0.len() + y] == pn);
    }
}

/// `allowed_ack_largest_err`'s two reads are the RFC's quantities: with every number the log holds below `next_pn`
/// (`parts::wf_pn`), a Largest Acknowledged it refuses is a packet the wire trace does not hold.
pub proof fn lemma_ack_largest_rfc(log: Seq<SpecOutDatagram>, k: PacketKind, largest: u64, next_pn: u64)
    requires
        pns_ok(log_pns(log, k), next_pn),
        crate::sent_store::allowed_ack_largest_err(largest, next_pn),
    ensures
        rfc_ack_refused(wire_trace(log), rfc_space(k), largest, crate::codes::PROTOCOL_VIOLATION),
{
    if rfc_was_sent(wire_trace(log), rfc_space(k), largest) {
        lemma_wire_sent_pns(log, k, largest);
        let l = log_pns(log, k);
        let y = choose|y: int| 0 <= y < l.len() && l[y] == largest;
        assert(l[y] < next_pn);
    }
}

} // verus!
