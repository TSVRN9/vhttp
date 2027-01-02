//! The open road: on a path whose address is validated (RFC 9000 §8.1) nothing but the congestion window and the path's size holds
//! a datagram back. `road_ok` is what a connection keeps of it (`conn_inv`); `lemma_never_small` is what its history adds: a path
//! validated by the handshake, whose challenges nobody answered, never failed its 1200 bytes (§14.2).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::path_heard::tr;
#[cfg(verus_keep_ghost)]
use super::path_run::{run_may, val_of, val_run};
use crate::amp::{validated_in, AmpEv};
#[cfg(verus_keep_ghost)]
use super::conn_vocab::unfold::*;
use crate::codes::{AEAD_CONF_LIMIT, MAX_CID_LEN, PN_MAX};
use crate::datagram::PathId;
use crate::path::{PathState, SpecPath};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{lost_pending, rec_has_backlog, stale_left, BURST, MAX_RECORDS, N_DATA};
#[cfg(verus_keep_ghost)]
use crate::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
use crate::datagram::MAX_DATAGRAM;
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::rec_exact;
use crate::payload::PacketKind;

verus! {

/// A path validated by its history: it is so, no amplification limit is on it, and it stands where its history left it.
pub open spec fn free_path(p: SpecPath) -> bool {
    &&& p.state is Validated
    &&& p.budget == u64::MAX
    &&& val_of(p) == val_run(p.amp_trace)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# In particular, receipt of a packet protected with
//# Handshake keys confirms that the peer successfully processed an
//# Initial packet.
/// A Handshake packet processed validated the address of the handshake's path; a validated path has no amplification limit left; the
/// active path is held, and if validated has a connection ID to send under; and the record table counts what it holds, no more.
#[verifier::opaque]
pub open spec fn road_ok(v: SpecConn) -> bool {
    let ps = v.paths.paths;
    &&& v.spaces.recv_h.received_pns() != Set::<u64>::empty() ==> ps.has(v.hs.hs_path) && validated_in(tr(ps, v.hs.hs_path))
    &&& forall|q: PathId| #[trigger] ps.has(q) && validated_in(tr(ps, q)) ==> free_path(ps.path(q))
    &&& ps.has(ps.active_spec())
    &&& validated_in(tr(ps, ps.active_spec())) ==> (ps.path(ps.active_spec()).dcid matches Some(c) && c.len() <= MAX_CID_LEN)
    &&& v.rs matches Some(r) ==> rec_exact(r)
}

/// RFC 9000 §14.2: once a Handshake packet came, the handshake's path has shown that it takes 1200 bytes.
#[verifier::opaque]
pub open spec fn hs_wide(v: SpecConn) -> bool {
    v.spaces.recv_h.received_pns() != Set::<u64>::empty() ==> v.paths.paths.path(v.hs.hs_path).mtu_ok
}

/// `road_ok` refuses a limit on what goes to a validated address.
pub proof fn lemma_road_rejects(v: SpecConn, q: PathId)
    requires
        v.paths.paths.has(q),
        validated_in(tr(v.paths.paths, q)),
        v.paths.paths.path(q).budget < u64::MAX,
    ensures
        !road_ok(v),
{
    reveal(road_ok);
}

/// A path none of whose challenges was answered did not fail its 1200 bytes: the handshake that validated it showed that it takes them.
pub proof fn lemma_never_small(t: Seq<AmpEv>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Answered),
    ensures
        !val_run(t).mtu_failed,
        val_run(t).state is Validated ==> val_run(t).mtu_ok,
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Answered) by {
            assert(d[i] == t[i]);
        }
        lemma_never_small(d);
        assert(!(t[t.len() - 1] is Answered));
    }
}

/// A connection with nothing received in the Handshake space, on paths not validated.
pub proof fn lemma_road_none(v: SpecConn)
    requires
        v.spaces.recv_h.received_pns() == Set::<u64>::empty(),
        v.paths.paths.has(v.paths.paths.active_spec()),
        v.rs matches Some(r) ==> rec_exact(r),
        forall|q: PathId| !validated_in(#[trigger] tr(v.paths.paths, q)),
    ensures
        road_ok(v),
{
    reveal(road_ok);
}

/// The path the connection is on is validated, and nobody answered a challenge there.
pub open spec fn on_open_road(v: SpecConn) -> bool {
    let t = tr(v.paths.paths, v.paths.paths.active_spec());
    validated_in(t) && forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Answered)
}

/// There the active path has no amplification limit (RFC 9000 §8.1), so the limit excuses no frame: in particular `done_owed`'s budget
/// condition holds of such a connection, and `conn_table_stuck` asks no less than a full table and an owed HANDSHAKE_DONE.
pub proof fn lemma_road_free(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
    ensures
        v.paths.paths.budget_spec(v.paths.paths.active_spec()) == u64::MAX,
{
    reveal(road_ok);
    let ps = v.paths.paths;
    assert(free_path(ps.path(ps.active_spec())));
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// There a 1-RTT probe always fits, while a packet number is left.
pub proof fn lemma_probe_fits(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.spaces.sent_1.next_pn < PN_MAX,
    ensures
        v.v_probe_fits(PacketKind::OneRtt),
{
    reveal(road_ok);
    let (ps, k) = (v.paths.paths, PacketKind::OneRtt);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_active_dcid_spec(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_probe_fits(v, k);
    lemma_unfold_v_sent(v, k);
}

/// Before the handshake is complete, once a Handshake packet came: a Handshake probe always fits, and a poll that left none it could send
/// left none owed.
pub proof fn lemma_hs_probe_gone(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        super::crypto_log::initial_ended(v),
        super::crypto_log::spaces_kept(v),
        v.spaces.recv_h.received_pns() != Set::<u64>::empty(),
        !v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_probes_out(),
        v.spaces.sent_h.next_pn < AEAD_CONF_LIMIT,
        v.v_client_scid_spec().len() <= MAX_CID_LEN,
    ensures
        v.rs matches Some(r) ==> r.probes_owed[1] == 0,
{
    reveal(road_ok);
    let (ps, k) = (v.paths.paths, PacketKind::Handshake);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_hs_keyed(v);
    lemma_unfold_v_client_scid_spec(v);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_probe_fits(v, k);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_probes_out(v);
    lemma_unfold_v_probe_owed_spec(v, k);
    assert(v.v_probe_fits(k));
}

/// Nor does anything keep that probe's timer from being set.
pub proof fn lemma_hs_pto_free(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        super::crypto_log::initial_ended(v),
        super::crypto_log::spaces_kept(v),
        v.spaces.recv_h.received_pns() != Set::<u64>::empty(),
        !v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.spaces.sent_h.next_pn < AEAD_CONF_LIMIT,
        v.v_client_scid_spec().len() <= MAX_CID_LEN,
    ensures
        !v.v_pto_blocked_spec(PacketKind::Handshake),
{
    reveal(road_ok);
    let (ps, k) = (v.paths.paths, PacketKind::Handshake);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_client_scid_spec(v);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_pto_blocked_spec(v, k);
}

/// And nothing keeps its timer from being set.
pub proof fn lemma_pto_free(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.spaces.sent_1.next_pn < PN_MAX,
    ensures
        !v.v_pto_blocked_spec(PacketKind::OneRtt),
{
    lemma_probe_fits(v);
    lemma_unfold_v_probe_fits(v, PacketKind::OneRtt);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_pto_blocked_spec(v, PacketKind::OneRtt);
}

/// So a poll that left none it could send left no 1-RTT probe owed.
pub proof fn lemma_probe_gone(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_probes_out(),
        v.spaces.sent_1.next_pn < PN_MAX,
    ensures
        v.rs matches Some(r) ==> r.probes_owed[2] == 0,
{
    lemma_probe_fits(v);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_probes_out(v);
    lemma_unfold_v_probe_owed_spec(v, PacketKind::OneRtt);
}

/// Loss recovery holds back no full datagram: its queue is empty, and the window, the burst limit and the record table have room.
pub open spec fn unheld(r: SpecRecovery, q: PathId) -> bool {
    &&& !rec_has_backlog(r)
    &&& r.space_gen[2] == 0
    &&& r.space_count[0] + r.space_count[1] + r.space_count[2] < N_DATA
    &&& r.cc[q].bytes_in_flight + MAX_DATAGRAM <= r.cc[q].cwnd
    &&& r.burst_sent + MAX_DATAGRAM <= BURST
}

/// `unheld` but for the records kept for probes, which a packet that carries HANDSHAKE_DONE may take of (`cc_gated`): the
/// table holds a place.
pub open spec fn unheld_places(r: SpecRecovery, q: PathId) -> bool {
    &&& !rec_has_backlog(r)
    &&& r.space_gen[2] == 0
    &&& r.space_count[0] + r.space_count[1] + r.space_count[2] < MAX_RECORDS
    &&& r.cc[q].bytes_in_flight + MAX_DATAGRAM <= r.cc[q].cwnd
    &&& r.burst_sent + MAX_DATAGRAM <= BURST
}

/// No probe is owed in the handshake's spaces: one would go before any data (QC6CUT5-R4).
pub open spec fn shakes_unowed(v: SpecConn) -> bool {
    v.rs matches Some(r) ==> r.probes_owed[0] == 0 && r.probes_owed[1] == 0
}

/// Once the handshake is complete both spaces are given up, and with them their probes (RFC 9002 §6.2.4, §6.4).
#[verifier::spinoff_prover]
pub proof fn lemma_shakes_unowed(v: SpecConn)
    requires
        crate::conn::conn_ld_ok(v),
        !v.live.live_i && !v.live.live_h,
    ensures
        shakes_unowed(v),
{
    reveal(crate::conn::conn_ld_ok);
    let (r, s) = (v.ld, v.ld.now_state());
    assert(crate::api_spec::ld_run::ld_fit(s)) by {
        if r.steps.len() > 0 {
            reveal(crate::api_spec::ld_run::ld_ok);
            assert(crate::api_spec::ld_run::ld_fit(r.steps[r.steps.len() - 1].to));
        } else {
            crate::api_spec::ld_run::lemma_ld_init_fit(r.first);
        }
    }
    assert(crate::api::recovery::rec_inv(s.v)) by {
        reveal(crate::api_spec::ld_run::ld_fit);
    }
    assert(s.v.space_gen[0] > 0 && s.v.space_gen[1] > 0) by {
        assert(v.rs->0.space_gen[0] != 0);
    }
    reveal(crate::api::recovery::rec_inv);
}

/// So of an open connection whose handshake is complete.
#[verifier::spinoff_prover]
pub proof fn lemma_done_unowed(v: SpecConn)
    requires
        crate::api::conn::conn_inv(v),
        v.v_live(PacketKind::OneRtt),
    ensures
        shakes_unowed(v),
{
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_live(v, PacketKind::Initial);
    lemma_unfold_v_live(v, PacketKind::Handshake);
    lemma_shakes_unowed(v);
}

/// On an open road a full 1-RTT datagram goes, unless loss recovery holds it back or no packet number is left.
pub proof fn lemma_full_fits(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.spaces.sent_1.next_pn < PN_MAX,
        v.rs matches Some(r) && (unheld(r, path_slot(v.paths.paths.active_spec())) || v.v_done_due(PacketKind::OneRtt) && unheld_places(r, path_slot(
            v.paths.paths.active_spec()))),
        shakes_unowed(v),
    ensures
        v.v_stream_fits(),
{
    reveal(road_ok);
    let (ps, k, r) = (v.paths.paths, PacketKind::OneRtt, v.rs->0);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    assert(r.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(stale_left(r) == 0);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_active_dcid_spec(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_tx_open(v);
    lemma_unfold_v_rec_room_ok(v, k);
    lemma_unfold_v_rec_room_for(v, k, v.v_done_due(k));
    lemma_unfold_v_rec_room_for(v, k, false);
    lemma_unfold_v_stream_fits(v);
}

/// Loss recovery holds back no Handshake packet of a full datagram: `unheld`; or its queue holds something, but no packet lost, and what it has
/// to free yet leaves room in the record table.
pub open spec fn hs_unheld(r: SpecRecovery, q: PathId) -> bool {
    unheld(r, q) || {
        &&& !lost_pending(r) && r.records_total < N_DATA
        &&& r.cc[q].bytes_in_flight + MAX_DATAGRAM <= r.cc[q].cwnd
        &&& r.burst_sent + MAX_DATAGRAM <= BURST
    }
}

/// Before the handshake is complete the 1-RTT space owes no probe (RFC 9002 §6.2.1), nor does a discarded Initial space.
#[verifier::spinoff_prover]
proof fn lemma_early_unowed(v: SpecConn)
    requires
        crate::conn::conn_ld_ok(v),
        !v.live.live_i,
        v.rs matches Some(r) && r.space_gen[1] == 0,
    ensures
        v.rs->0.probes_owed[0] == 0 && v.rs->0.probes_owed[2] == 0,
{
    reveal(crate::conn::conn_ld_ok);
    super::ld_out::lemma_owes_apart(v.ld, v.ld.steps.len() as int);
    reveal(super::ld_out::owes_apart);
    assert(v.rs->0.space_gen[0] > 0) by {
        assert(v.rs->0.space_gen[0] != 0);
    }
}

/// Before the handshake is complete, once a Handshake packet came: a poll that found nothing more to send left no CRYPTO data of the Handshake
/// space that could go.
pub proof fn lemma_hs_crypto_gone(v: SpecConn)
    requires
        crate::conn::conn_ld_ok(v),
        road_ok(v),
        on_open_road(v),
        super::crypto_log::initial_ended(v),
        super::crypto_log::spaces_kept(v),
        v.spaces.recv_h.received_pns() != Set::<u64>::empty(),
        !v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_crypto_out(),
        v.spaces.sent_h.next_pn < AEAD_CONF_LIMIT,
        v.v_client_scid_spec().len() <= MAX_CID_LEN,
        v.rs matches Some(r) && hs_unheld(r, path_slot(v.paths.paths.active_spec())) && r.space_gen[1] == 0,
    ensures
        !v.v_crypto_due(PacketKind::Handshake),
        v.live.live_h,
{
    reveal(road_ok);
    let (ps, k, r) = (v.paths.paths, PacketKind::Handshake, v.rs->0);
    let p = ps.path(ps.active_spec());
    assert(free_path(p));
    assert(ps.ever(ps.active_spec()) ==> tr(ps, ps.active_spec()) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    if unheld(r, path_slot(ps.active_spec())) {
        assert(r.backlog =~= Seq::<SpecRecBatch>::empty());
        assert(stale_left(r) == 0);
    }
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_live(v, k);
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_client_scid_spec(v);
    lemma_unfold_v_left_for_ack(v);
    lemma_unfold_v_header_bytes_spec(v, k);
    lemma_unfold_v_room_spec(v, k, v.v_left_for_ack() as nat);
    lemma_unfold_v_sent(v, k);
    lemma_unfold_v_rec_room_ok(v, k);
    lemma_unfold_v_rec_room_for(v, k, v.v_done_due(k));
    lemma_unfold_v_rec_room_for(v, k, false);
    lemma_unfold_v_crypto_fits(v, k);
    lemma_unfold_v_crypto_out(v);
    assert(!v.live.live_i);
    lemma_early_unowed(v);
    assert(v.v_crypto_fits(k));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# An endpoint MUST NOT delay transmission of a
//# packet containing a PATH_RESPONSE frame unless constrained by
//# congestion control.
/// On an open road a poll that found nothing more to send left the active path no PATH_RESPONSE owed, while congestion control leaves
/// room for a full datagram and a record is left.
#[verifier::spinoff_prover]
pub proof fn lemma_echoes_gone(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_paths_out(),
        v.rs matches Some(r) && {
            let q = path_slot(v.paths.paths.active_spec());
            &&& !rec_has_backlog(r)
            &&& r.space_gen[2] == 0
            &&& r.space_count[0] + r.space_count[1] + r.space_count[2] < MAX_RECORDS
            &&& r.cc[q].bytes_in_flight + MAX_DATAGRAM <= r.cc[q].cwnd
            &&& r.burst_sent + MAX_DATAGRAM <= BURST
        },
    ensures
        v.paths.paths.path(v.paths.paths.active_spec()).responses.len() == 0,
{
    reveal(road_ok);
    let (ps, r) = (v.paths.paths, v.rs->0);
    let id = ps.active_spec();
    let p = ps.path(id);
    assert(free_path(p));
    assert(ps.ever(id) ==> tr(ps, id) == p.amp_trace);
    lemma_never_small(p.amp_trace);
    assert(val_of(p).mtu_failed == p.mtu_failed);
    assert(r.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(stale_left(r) == 0);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_paths_out(v);
    lemma_unfold_v_path_owes(v, id);
    lemma_unfold_v_path_fits(v, id);
}

/// So a poll that found nothing more to send left no frame owed that may go in a 1-RTT packet.
pub proof fn lemma_owed_gone(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_streams_out(),
        v.spaces.sent_1.next_pn < PN_MAX,
        v.rs matches Some(r) && (unheld(r, path_slot(v.paths.paths.active_spec())) || v.v_done_due(PacketKind::OneRtt) && unheld_places(r, path_slot(
            v.paths.paths.active_spec()))),
        shakes_unowed(v),
    ensures
        v.v_owed_clear(),
{
    lemma_full_fits(v);
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_streams_out(v);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a
//# HANDSHAKE_DONE frame as soon as the handshake is complete.
/// And no HANDSHAKE_DONE owed, while the table of packets sent holds a place.
pub proof fn lemma_done_gone(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_live(PacketKind::OneRtt),
        v.v_phase_spec() is Open,
        v.v_streams_out(),
        v.spaces.sent_1.next_pn < PN_MAX,
        v.rs matches Some(r) && unheld_places(r, path_slot(v.paths.paths.active_spec())),
        shakes_unowed(v),
    ensures
        !(v.v_done_state() is Pending),
{
    lemma_unfold_v_live(v, PacketKind::OneRtt);
    lemma_unfold_v_done_due(v, PacketKind::OneRtt);
    lemma_unfold_v_done_state(v);
    if v.v_done_due(PacketKind::OneRtt) {
        lemma_owed_gone(v);
        lemma_unfold_v_owed_clear(v);
    }
}

} // verus!
