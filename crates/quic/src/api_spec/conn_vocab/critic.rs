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

/// A timer spends the last unused ID on some other path, or takes the ID from the last validated path `b`, and then reverts to the older
/// `a`, none being unused now (RFC 9000 §9.3.2: "an endpoint MUST revert to using the last validated peer address").
pub proof fn lemma_reverts_past_the_last_rejects(old: SpecConn, new: SpecConn, now: u64, rand: Seq<u8>, a: PathId, b: PathId)
    requires
        old.paths.paths.active_spec() != a,
        new.paths.paths.active_spec() == a && a != b,
        new.paths.paths.hist_spec() == seq![a, b],
        crate::api_spec::p10a::usable(new.paths.paths, b),
        old.paths.paths.path(b).dcid is Some || !crate::api_spec::p10a::all_used(old.cids.peer_cids.entries()),
    ensures
        !conn_step_on_timeout(old, new, now, rand),
{
    super::unfold::lemma_unfold_v_timed_out(new, old, now);
    crate::api_spec::p10a::lemma_fallback_home_rejects(new.paths.paths, old.paths.paths, old.cids.peer_cids.entries(), a, b);
}

/// The same server closes instead, before any deadline.
pub proof fn lemma_spends_the_last_id_and_closes_rejects(old: SpecConn, new: SpecConn, now: u64, rand: Seq<u8>, b: PathId)
    requires
        !(old.v_phase_spec() is Closed),
        new.v_phase_spec() is Closed,
        !old.v_deadline_passed(new.v_now_spec()),
        new.paths.paths.has(b) && crate::path::usable(new.paths.paths.path(b)),
        old.paths.paths.path(b).dcid is Some || !crate::api_spec::p10a::all_used(old.cids.peer_cids.entries()),
    ensures
        !conn_step_on_timeout(old, new, now, rand),
{
    super::unfold::lemma_unfold_v_timed_out(new, old, now);
}

/// A poll that returns a datagram of no packets: nothing on the wire, and nothing the log could say of it (docs/rca/2026-12-24-logged-not-sent.md).
pub proof fn lemma_poll_empty_dgram_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        d.packets.len() == 0,
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        super::unfold::lemma_unfold_v_transmit_ok(old, new, d);
    }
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
        forall|i: int, j: int| 0 <= i < packets.len() && 0 <= j < packets[i].frames.len() ==> !((#[trigger] packets[i].frames[j]) is ConnectionClose),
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
            let (i, m) = choose|i: int, m: crate::conn::RxQ| #[trigger] crate::conn::frame_ends(crate::conn::rxq_of(v), p.kind, p.dcid, p.frames, i, m, None, true);
            assert(!(packets[n].frames[i] is ConnectionClose));
        }
    }
}

/// An owed ACK forgotten, no packet of its space having gone out (RFC 9000 §13.2.1): refused.
pub proof fn lemma_poll_forgets_ack_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, k: PacketKind)
    requires
        old.v_recv(k).unreported() != Set::<u64>::empty(),
        new.v_recv(k).unreported() == Set::<u64>::empty(),
        forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).kind != k,
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        super::unfold::lemma_unfold_v_transmit_ok(old, new, d);
        assert(crate::conn::acks_told(old.v_recv(k), new.v_recv(k), k, d.packets));
        reveal(crate::conn::acks_told);
    }
}

/// A poll that sends nothing forgets what space `k` owes an ACK for (RFC 9000 §13.2.1): refused.
pub proof fn lemma_poll_drops_ack_silent_rejects(old: SpecConn, new: SpecConn, now: u64, k: PacketKind)
    requires
        new.v_phase_spec() is Open,
        old.v_recv(k).eliciting_since_ack() > 0,
        new.v_recv(k).eliciting_since_ack() == 0,
    ensures
        !conn_step_poll_transmit(old, new, now, None),
{
}

/// The call that completes the handshake, or a later one, moves what a space still in use owes an ACK for: refused.
pub proof fn lemma_complete_moves_ack_rejects(old: SpecConn, new: SpecConn, alpn: Seq<u8>, now: u64, rand: Seq<u8>, k: PacketKind)
    requires
        crate::api::conn::conn_inv(new),
        new.v_phase_spec() is Open,
        new.v_live(k),
        new.v_recv(k) != old.v_recv(k),
    ensures
        !conn_step_on_handshake_complete(old, new, alpn, now, rand),
{
    super::unfold::lemma_unfold_v_recv(old, k);
    super::unfold::lemma_unfold_v_recv(new, k);
}

/// A poll that sends nothing leaves a NEW_CONNECTION_ID waiting, or a RETIRE_CONNECTION_ID that may go, though a 1-RTT packet fits
/// (RFC 9000 §19.15: a retirement asked for MUST be sent): refused.
pub proof fn lemma_poll_keeps_cid_frame_rejects(old: SpecConn, new: SpecConn, now: u64)
    requires
        new.v_phase_spec() is Open,
        new.live.complete,
        new.v_stream_fits(),
        new.cids.local_cids.pending_spec().len() > 0 || !new.cids.peer_cids.retires_clear(),
    ensures
        !conn_step_poll_transmit(old, new, now, None),
{
    if conn_step_poll_transmit(old, new, now, None) {
        super::unfold::lemma_unfold_v_streams_out(new);
        super::unfold::lemma_unfold_v_owed_clear(new);
        reveal(crate::cid::cids_clear);
    }
}

/// A closing connection that has told the peer nothing, polled and silent though the path has room for the close and it has numbers left
/// (RFC 9000 §10.3: it MUST use a CONNECTION_CLOSE if it is able to; §12.3: with none left it may send nothing): refused.
pub proof fn lemma_poll_sits_on_close_rejects(old: SpecConn, new: SpecConn, now: u64)
    requires
        new.v_phase_spec() is Closing,
        new.v_closes() == 0,
        new.v_budget_at(new.paths.paths.active_spec()) >= crate::conn::CLOSE_DATAGRAM_MAX,
        !new.v_pn_dry(),
    ensures
        !conn_step_poll_transmit(old, new, now, None),
{
    super::unfold::lemma_unfold_v_close_out(new);
    super::trans::lemma_pn_dry_out(new);
}

/// A Handshake packet built before TLS has given the Handshake keys, which nothing can seal: refused.
pub proof fn lemma_poll_unkeyed_handshake_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, i: int)
    requires
        0 <= i < d.packets.len(),
        d.packets[i].kind is Handshake,
        old.v_tls_out().h.len() == 0,
        old.v_live(PacketKind::Initial),
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        assert(old.v_tx_keyed(d.packets[i].kind));
        super::unfold::lemma_unfold_v_tx_keyed(old, d.packets[i].kind);
        super::unfold::lemma_unfold_v_hs_keyed(old);
    }
}

/// A packet retires the connection ID it is sent to, the client's active one of sequence number `s` (RFC 9000 §19.16): refused.
pub proof fn lemma_poll_retires_own_dcid_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, i: int, j: int, s: u64)
    requires
        0 <= i < d.packets.len(),
        0 <= j < d.packets[i].frames.len(),
        d.packets[i].frames[j] == SpecFrame::RetireConnectionId(s),
        crate::cid::peer_has_seq(old.cids.peer_cids.entries(), s),
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        super::unfold::lemma_unfold_v_transmit_ok(old, new, d);
        super::unfold::lemma_unfold_v_packet_said(new, old, d.packets[i]);
        assert(new.v_packet_said(old, d.packets[i]));
        reveal(crate::api_spec::acks::frames_retire);
    }
}

/// A 1-RTT packet that retires a connection ID goes to one that is not active (§19.16, §5.1.2): refused.
pub proof fn lemma_poll_retires_from_retired_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, i: int, j: int)
    requires
        0 <= i < d.packets.len(),
        d.packets[i].kind is OneRtt,
        0 <= j < d.packets[i].frames.len(),
        d.packets[i].frames[j] is RetireConnectionId,
        !crate::cid::peer_has_cid(old.cids.peer_cids.entries(), d.packets[i].dcid),
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        super::unfold::lemma_unfold_v_transmit_ok(old, new, d);
        super::unfold::lemma_unfold_v_packet_said(new, old, d.packets[i]);
        assert(new.v_packet_said(old, d.packets[i]));
        reveal(crate::api_spec::acks::retires_other);
    }
}

/// A packet of nothing but an ACK, though no ack-eliciting packet came since the last one, or that leaves another allowed
/// for the same one (RFC 9000 §13.2.1): refused.
pub proof fn lemma_poll_lone_ack_rejects(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram, i: int)
    requires
        0 <= i < d.packets.len(),
        crate::conn::only_acks(d.packets[i]),
        !old.v_recv(d.packets[i].kind).ack_only_allowed_spec() || new.v_recv(d.packets[i].kind).ack_only_allowed_spec(),
    ensures
        !conn_step_poll_transmit(old, new, now, Some(d)),
{
    if conn_step_poll_transmit(old, new, now, Some(d)) {
        super::unfold::lemma_unfold_v_transmit_ok(old, new, d);
        let k = d.packets[i].kind;
        assert(crate::conn::acks_told(old.v_recv(k), new.v_recv(k), k, d.packets));
        reveal(crate::conn::acks_told);
    }
}

/// The peer's CONNECTION_CLOSE ends the connection without draining it (RFC 9000 §10.2.2): refused.
pub proof fn lemma_datagram_close_undrained_rejects(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    p: SpecPlain,
    now: u64,
    rand: Seq<u8>,
)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Closed,
        p.frames.len() == 1,
        p.frames[0] is ConnectionClose,
    ensures
        !conn_step_on_datagram(old, new, path, len, seq![p], None, now, rand),
{
    let ps = seq![p];
    if conn_step_on_datagram(old, new, path, len, ps, None, now, rand) {
        reveal(crate::conn::conn_frames_judged);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(old, path, len, v0)
            && #[trigger] crate::conn::packets_from(v0, path, len, ps, n, v, new, None);
        reveal(crate::conn::packet_stops);
        reveal(crate::conn::frames_end);
        assert(n == 0 && ps[n] == p);
        let (i, m) = choose|i: int, m: crate::conn::RxQ| #[trigger] crate::conn::frame_ends(crate::conn::rxq_of(v), p.kind, p.dcid, p.frames, i, m, None, false);
        assert(i == 0);
    }
}

/// A Retire Prior To that passes a sequence number, with no RETIRE_CONNECTION_ID owed for it (RFC 9000 §19.15): refused.
pub proof fn lemma_retire_left_out_rejects(p: PeerCids, p2: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, s: u64)
    requires
        p.largest_rpt_spec() <= s < rpt,
        !p2.retire_pending_spec().contains(s),
    ensures
        !crate::conn::new_cid_moves(p, limit, seq, rpt, cid, token, p2),
{
    let r = p.largest_rpt_spec();
    if crate::conn::new_cid_moves(p, limit, seq, rpt, cid, token, p2) {
        assert(p2.retire_pending_spec()[p.retire_pending_spec().len() + (s - r)] == s);
    }
}

/// A STOP_SENDING that leaves our sending part running, or resets it with another code than `echo_code` of the peer's
/// (RFC 9000 §3.5, RFC 9114 §4.1.1): refused.
pub proof fn lemma_stop_ignored_rejects(s: Streams, s2: Streams, id: u64, code: u64)
    requires
        s.tx_part(id) matches Some(p) && p.state() is Send || id % 4 == 0 && s.tx_part(id) is None && !s.ids_spec().peer_created_spec(id),
        s2.reset_code(id) != Some(crate::send_stream::echo_code(code)),
    ensures
        !crate::conn::streams_move(s, SpecFrame::StopSending { stream_id: id, error_code: code }, s2),
{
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

/// What the step's marks (`conn_took_logged`) say of its log.
proof fn lemma_step_marks(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>) -> (took: Seq<bool>)
    requires
        conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
    ensures
        took.len() == packets.len(),
        crate::conn::conn_marked(old, new, path, len, packets, error, took),
        new.rx_log == old.rx_log + crate::rfc_conn::marked_pkts(path, crate::rfc_conn::rx_time(old, now), old.out_log.len(), packets, took),
{
    reveal(crate::rfc_conn::conn_took_logged);
    choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] new.v_dgram_in(old, packets, took, error)
        && crate::rfc_conn::conn_took_logged(old, new, path, len, now, packets, error, took)
}

/// The client moved: its newest packet, no probe, came from `path`, for which there is a connection ID and which is not too small; the
/// connection stays where it was. Refused (RFC 9000 §9.3).
pub proof fn lemma_datagram_stays_behind_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, p: SpecPlain, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_has_path(path),
        old.v_gate_spec(path, len, p),
        p.kind is OneRtt,
        p.frames == seq![SpecFrame::Ping],
        new.v_recv(PacketKind::OneRtt).largest_spec() == Some(p.pn),
        new.paths.paths.active_spec() != path,
        crate::api_spec::conn_paths::reaches(new.paths.paths, path),
    ensures
        !conn_step_on_datagram(old, new, path, len, seq![p], error, now, rand),
{
    let ps = seq![p];
    if conn_step_on_datagram(old, new, path, len, ps, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, ps, error, now, rand);
        crate::conn::lemma_first_marked(old, new, path, len, ps, error, took);
        crate::conn::lemma_last_followed(old, new, path, len, ps, error, took);
        assert(p.frames[0] == SpecFrame::Ping);
    }
}

/// A path validated by nothing: event `n` of path `q` validates it, and no packet processed in the step did. Refused
/// (`paths_by`), so what is sent there stays within three times what came.
pub proof fn lemma_datagram_validates_unasked_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, q: PathId, n: int)
    requires
        crate::api_spec::path_heard::tr(old.paths.paths, q).len() <= n < crate::api_spec::path_heard::tr(new.paths.paths, q).len(),
        crate::api_spec::path_heard::tr(new.paths.paths, q)[n] is Validated || crate::api_spec::path_heard::tr(new.paths.paths, q)[n] is Answered,
        forall|k: int| !#[trigger] crate::rfc_conn::validated_by(old, new, path, q, crate::api_spec::path_heard::tr(new.paths.paths, q)[n], k),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] new.v_dgram_in(old, packets, took, error)
            && crate::rfc_conn::conn_took_logged(old, new, path, len, now, packets, error, took);
        let k = crate::rfc_conn::lemma_validated_by(old, new, path, len, now, packets, error, took, q, n);
        assert(false);
    }
}

/// An entry left out: the first packet of a datagram on a path the connection knows passes the gate, and the log does not have
/// it next. Refused (`conn_took_logged`), so no packet is dropped in silence.
pub proof fn lemma_datagram_hides_packet_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        old.v_has_path(path),
        packets.len() > 0,
        old.v_gate_spec(path, len, packets[0]),
        !(old.rx_log.len() < new.rx_log.len() && new.rx_log[old.rx_log.len() as int] == (RxPkt { path, now: crate::rfc_conn::rx_time(old, now), sent: old.out_log.len(), p: packets[0] })),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, packets, error, now, rand);
        crate::conn::lemma_first_marked(old, new, path, len, packets, error, took);
        crate::rfc_conn::lemma_marked_first(path, crate::rfc_conn::rx_time(old, now), old.out_log.len(), packets, took);
    }
}

/// An entry invented: the datagram's one packet does not pass the gate, and the log grew. Refused.
pub proof fn lemma_datagram_invents_packet_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        old.v_has_path(path),
        packets.len() == 1,
        !old.v_gate_spec(path, len, packets[0]),
        new.rx_log != old.rx_log,
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, packets, error, now, rand);
        crate::conn::lemma_first_marked(old, new, path, len, packets, error, took);
        reveal_with_fuel(crate::rfc_conn::marked_pkts, 2);
        assert(!took[0]);
        assert(old.rx_log + Seq::<RxPkt>::empty() =~= old.rx_log);
    }
}

/// An acknowledgement from a packet not processed: the datagram's one packet does not pass the gate, and the recovery took its ACK
/// frame all the same (RFC 9001 §6.1 would let a key update start on it). Refused, also where the connection closed.
pub proof fn lemma_datagram_acks_unprocessed_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>, i: int)
    requires
        old.v_phase_spec() is Open,
        old.v_has_path(path),
        packets.len() == 1,
        !old.v_gate_spec(path, len, packets[0]),
        old.ld.steps.len() <= i < new.ld.steps.len(),
        new.ld.steps[i].act is Named,
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] new.v_dgram_in(old, packets, took, error)
            && crate::rfc_conn::conn_took_logged(old, new, path, len, now, packets, error, took);
        let (k, a) = crate::api_spec::ld_from::theorem_named_logged_rfc9001_6_1(old, new, path, len, now, packets, error, took, i);
        if new.rx_log == old.rx_log {
            assert(false);
        }
        lemma_datagram_invents_packet_rejects(old, new, path, len, packets, error, now, rand);
    }
}

/// A later packet left out: an Initial packet with a PING and, coalesced behind it, a Handshake packet, both of which pass the
/// gate. The connection goes on and the log has not grown by both. Refused: what the gate reads between two packets is
/// pinned (`gate_moves`), so the second cannot be called a duplicate, or its key gone.
pub proof fn lemma_datagram_hides_second_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_has_path(path),
        packets.len() == 2,
        packets[0].kind is Initial,
        packets[1].kind is Handshake,
        packets[0].frames == seq![SpecFrame::Ping],
        packets[1].dcid == packets[0].dcid,
        old.v_gate_spec(path, len, packets[0]),
        old.v_gate_spec(path, len, packets[1]),
        new.rx_log.len() != old.rx_log.len() + 2,
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, packets, error, now, rand);
        let (p, q, first) = (packets[0], packets[1], packets[0].dcid);
        crate::conn::lemma_first_marked(old, new, path, len, packets, error, took);
        reveal(crate::conn::conn_marked);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(old, path, len, v0)
            && #[trigger] crate::conn::marks_from(v0, path, len, packets, n, v, new, error, took);
        assert(v0.v_gate_spec(path, len, p) && v0.v_gate_spec(path, len, q));
        reveal(crate::conn::packet_stops);
        reveal_with_fuel(crate::conn::marks_run, 3);
        if n == 0 {
            assert(false);
        }
        let (a, b) = (packets.take(n), took.take(n));
        assert(b.len() == n && a[0] == p && b[0] == took[0]);
        if n == 2 {
            assert(a.last() == q && b.last() == took[1]);
            let m = choose|m: SpecConn| crate::conn::marks_run(v0, path, len, first, a.drop_last(), b.drop_last(), m) && #[trigger] crate::conn::packet_runs(m, path, len, first, q, v)
                && b.last() == crate::conn::packet_taken(m, path, len, first, q);
            lemma_ping_ran(v0, path, len, first, a.drop_last(), b.drop_last(), m, p, q);
            assert forall|i: int| 0 <= i < took.len() implies #[trigger] took[i] by {}
            crate::rfc_conn::lemma_marked_first(path, crate::rfc_conn::rx_time(old, now), old.out_log.len(), packets, took);
        } else {
            lemma_ping_ran(v0, path, len, first, a, b, v, p, q);
        }
    }
}

/// The first packet passes the gate and is dropped, as if the path table had no room for its path; it has. Refused.
pub proof fn lemma_datagram_no_room_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64,
    rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        !old.v_has_path(path) && !crate::conn::no_room(old, path),
        packets.len() == 1,
        old.v_gate_spec(path, len, packets[0]),
        new.v_phase_spec() is Open,
        !new.v_has_path(path),
    ensures
        !conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, packets, error, now, rand);
        reveal(crate::conn::conn_marked);
        reveal(crate::conn::packet_stops);
        reveal(crate::conn::packet_runs);
        reveal(crate::conn::gate_moves);
        reveal_with_fuel(crate::conn::marks_run, 2);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(old, path, len, v0)
            && #[trigger] crate::conn::marks_from(v0, path, len, packets, n, v, new, error, took);
        assert(v0.v_gate_spec(path, len, packets[0]));
        if n == 1 {
            assert(packets.take(1).last() == packets[0]);
            assert(v.v_has_path(path));
        }
    }
}

/// A datagram without a packet that opens moves the record of the numbers received, so that packets to come would be called
/// duplicates. Refused.
pub proof fn lemma_datagram_moves_record_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, k: PacketKind)
    requires
        new.v_phase_spec() is Open,
        new.v_recv(k) != old.v_recv(k),
    ensures
        !conn_step_on_datagram(old, new, path, len, Seq::empty(), error, now, rand),
{
    reveal(crate::conn::conn_frames_judged);
}

/// A datagram takes a path though no packet of it opened, or the one in error is not to be processed: a made-up address would
/// hold one of the `MAX_PATHS` for good (docs/rca/2026-12-24-slot-before-open.md; RFC 9000 §9). Refused.
pub proof fn lemma_unopened_path_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, q: PathId)
    requires
        old.v_phase_spec() is Open,
        error matches Some((_, h)) ==> !old.v_gate_spec(path, len, h),
        !old.v_has_path(q),
        new.v_has_path(q),
    ensures
        !conn_step_on_datagram(old, new, path, len, Seq::empty(), error, now, rand),
{
    if conn_step_on_datagram(old, new, path, len, Seq::empty(), error, now, rand) {
        reveal(crate::conn::conn_frames_judged);
        assert(new.paths.paths.has(q));
        assert(q == path);
    }
}

/// The one packet of a datagram is taken, the connection goes on, and the space's debt is not what the packet makes it (RFC
/// 9000 §13.2.1): refused.
proof fn lemma_datagram_debt_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, p: SpecPlain, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_has_path(path),
        old.v_gate_spec(path, len, p),
        forall|t: u64| !#[trigger] new.v_recv(p.kind).noted(old.v_recv(p.kind), p.pn, t, crate::payload::frames_elicit(p.frames)),
    ensures
        !conn_step_on_datagram(old, new, path, len, seq![p], error, now, rand),
{
    let ps = seq![p];
    if conn_step_on_datagram(old, new, path, len, ps, error, now, rand) {
        let took = lemma_step_marks(old, new, path, len, ps, error, now, rand);
        reveal(crate::conn::conn_marked);
        reveal(crate::conn::packet_stops);
        reveal(crate::conn::packet_runs);
        reveal(crate::conn::gate_moves);
        reveal_with_fuel(crate::conn::marks_run, 2);
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| crate::conn::conn_counted(old, path, len, v0)
            && #[trigger] crate::conn::marks_from(v0, path, len, ps, n, v, new, error, took);
        assert(v0.v_gate_spec(path, len, p));
        assert(v0.v_recv(p.kind) == old.v_recv(p.kind));
        if n == 1 {
            assert(ps.take(1).last() == p);
            assert(v.v_recv(p.kind).noted(old.v_recv(p.kind), p.pn, v0.v_now_spec(), crate::payload::frames_elicit(p.frames)));
            assert(new.v_recv(p.kind) == v.v_recv(p.kind));
        }
    }
}

/// An ack-eliciting packet is taken and never noted as owed an ACK: its number is not among those to report, or no such packet
/// is counted, or none has a time (RFC 9000 §13.2.1). Refused.
pub proof fn lemma_datagram_owes_no_ack_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, p: SpecPlain, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_has_path(path),
        old.v_gate_spec(path, len, p),
        crate::payload::frames_elicit(p.frames),
        !new.v_recv(p.kind).unreported().contains(p.pn) || new.v_recv(p.kind).eliciting_since_ack() == 0 || new.v_recv(p.kind).first_unacked() is None,
    ensures
        !conn_step_on_datagram(old, new, path, len, seq![p], error, now, rand),
{
    reveal(crate::ack_track::RecvPns::noted);
    lemma_datagram_debt_rejects(old, new, path, len, p, error, now, rand);
}

/// A packet that elicits no ACK lets one go (§13.2.1: "MUST NOT send a non-ack-eliciting packet in response to a
/// non-ack-eliciting packet"): refused.
pub proof fn lemma_datagram_owes_ack_for_ack_rejects(old: SpecConn, new: SpecConn, path: PathId, len: usize, p: SpecPlain, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_has_path(path),
        old.v_gate_spec(path, len, p),
        !crate::payload::frames_elicit(p.frames),
        new.v_recv(p.kind).eliciting_since_ack() != old.v_recv(p.kind).eliciting_since_ack(),
    ensures
        !conn_step_on_datagram(old, new, path, len, seq![p], error, now, rand),
{
    reveal(crate::ack_track::RecvPns::noted);
    lemma_datagram_debt_rejects(old, new, path, len, p, error, now, rand);
}

/// The Initial packet `p` with a PING ran: a Handshake packet `q` that passed the gate before it still does.
proof fn lemma_ping_ran(v0: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, m: SpecConn, p: SpecPlain, q: SpecPlain)
    requires
        ps.len() == 1,
        ps[0] == p,
        crate::conn::marks_run(v0, path, len, first, ps, took, m),
        p.kind is Initial,
        q.kind is Handshake,
        p.frames == seq![SpecFrame::Ping],
        p.dcid == first,
        q.dcid == first,
        v0.v_gate_spec(path, len, p),
        v0.v_gate_spec(path, len, q),
        v0.v_has_path(path),
    ensures
        crate::conn::packet_taken(m, path, len, first, q),
        m.v_has_path(path),
{
    reveal_with_fuel(crate::conn::marks_run, 2);
    assert(ps.last() == p);
    assert(crate::conn::packet_runs(v0, path, len, first, p, m));
    reveal(crate::conn::packet_runs);
    reveal(crate::conn::gate_moves);
    let x = choose|x: crate::conn::RxQ| #[trigger] crate::conn::frames_run(crate::conn::rxq_of(v0), p.kind, p.dcid, p.frames, x)
        && crate::conn::packet_settles(p.kind, x, crate::conn::rxq_of(m));
    assert(x == crate::conn::rxq_of(v0)) by {
        reveal_with_fuel(crate::conn::frames_run, 2);
        reveal(crate::conn::frame_moves);
        assert(p.frames.last() == SpecFrame::Ping);
    }
    reveal_with_fuel(v_count_ch, 2);
    assert(p.frames.drop_last() =~= Seq::<SpecFrame>::empty());
    super::unfold::lemma_unfold_v_count_ch(p.frames);
    super::unfold::lemma_unfold_v_count_ch(p.frames.drop_last());
    assert(v_count_ch(p.frames) == 0);
    assert(m.v_recv(q.kind) == v0.v_recv(q.kind));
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

proof fn lemma_phase_of(b: u8, spin: u8, k: u8, n: u8)
    by (bit_vector)
    requires
        b == 0x40u8 | spin | k | n,
        spin == 0u8 || spin == 0x20u8,
        k == 0u8 || k == 4u8,
        n <= 3u8,
    ensures
        b & 4u8 == k,
        b & 0x80u8 == 0,
{
}

proof fn lemma_mask_is(hp: Seq<u8>, s: Seq<u8>)
    ensures
        crate::hp::rfc_hp_mask(hp, s).len() == 5,
{
}

/// The Key Phase bit of a 1-RTT packet is the one it was protected under (RFC 9000 §17.3.1).
pub proof fn lemma_phase_kept(p: SpecOutPacket, k: crate::aead::SpecKeys, kp: bool)
    requires
        crate::protect::protect_ok(p),
        p.kind is OneRtt,
    ensures
        crate::api_spec::p4d::kp_bit(crate::protect::rfc_protect_g(p, k, kp), (1 + p.dcid.len()) as nat, k.hp) == kp,
{
    let h = crate::protect::spec_header_bytes_kp(p, kp);
    let o = (h.len() - p.pn_len) as nat;
    crate::protect::lemma_header_len(p);
    crate::protect::lemma_protect_g(p, k, kp);
    crate::protect::lemma_rfc_protect_g_len(p, k, kp);
    crate::pn::lemma_pn_roundtrip(p.pn, p.pn_len as nat);
    assert(o == 1 + p.dcid.len());
    let w = h + crypto::gcm::spec_gcm_seal(k.key, crate::aead::rfc_nonce(k.iv, p.pn), h, crate::protect::spec_plaintext(p));
    let mask = crate::hp::rfc_hp_mask(k.hp, crate::hp::rfc_sample(w, o));
    lemma_mask_is(k.hp, crate::hp::rfc_sample(w, o));
    crate::hp::lemma_hp_frame(w, o, mask);
    crate::hp::lemma_hp_roundtrip(w, o, mask);
    lemma_phase_of(h[0], if p.spin { 0x20u8 } else { 0u8 }, if kp { 4u8 } else { 0u8 }, (p.pn_len - 1) as u8);
    assert(w[0] == h[0]);
}

} // verus!
