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
use crate::codes::{MAX_CID_LEN, PN_MAX};
use crate::datagram::PathId;
use crate::path::{PathState, SpecPath};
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
/// active path is held, and if validated has a connection ID to send under.
#[verifier::opaque]
pub open spec fn road_ok(v: SpecConn) -> bool {
    let ps = v.paths.paths;
    &&& v.spaces.recv_h.received_pns() != Set::<u64>::empty() ==> ps.has(v.hs.hs_path) && validated_in(tr(ps, v.hs.hs_path))
    &&& forall|q: PathId| #[trigger] ps.has(q) && validated_in(tr(ps, q)) ==> free_path(ps.path(q))
    &&& ps.has(ps.active_spec())
    &&& validated_in(tr(ps, ps.active_spec())) ==> (ps.path(ps.active_spec()).dcid matches Some(c) && c.len() <= MAX_CID_LEN)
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

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// There a 1-RTT probe always fits, while a packet number is left.
#[verifier::spinoff_prover]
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

} // verus!
