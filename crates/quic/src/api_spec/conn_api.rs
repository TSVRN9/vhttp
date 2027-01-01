//! The rest of quic's API-level specs (SC-3): `next_timeout`'s relation, the route view and `route_spec`, and the
//! recovery view `SpecRecovery` that `RecoveryApi` (Task 20) is stated over.
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::conn::later;
use crate::datagram::PathId;
use crate::payload::PacketKind;
use crate::route::{SpecRoute, SpecTable};
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::route::rfc_route;

verus! {

/// `next_timeout`'s result for `c`, as `Connection::next_timeout` ensures it today: it covers every deadline
/// `on_timeout` and `poll_transmit` act on, and is later than any `now` every timer is later than. (A functional
/// `next_timeout_spec`, the minimum of the terms, is Task 20's call: today's contract is this relation.)
pub open spec fn next_timeout_ok(c: SpecConn, r: Option<u64>) -> bool {
    &&& c.v_timers_cover(r)
    // QC6-CUT4 (class C7): RFC 9002 §6.2.1's PTO timer is set while a record is in flight on the budgeted chain.
    &&& c.v_rec_armed(r)
    // RFC 9002 §6.2.1 across the spaces: of the recovery, only the one loss detection timer of A.8, never a PTO beside a
    // loss time.
    &&& c.v_ld_alone(r)
    // RFC 9002 §7.7: a connection the burst limit stops has a timer (or the client's next bytes) still to come.
    &&& c.v_burst_armed(r)
    &&& forall|now: u64| #[trigger] c.v_timers_later(now) && c.v_acks_later(now) ==> later(r, now)
}

/// The route table's view is `quic::route::SpecTable` (cids, reset tokens, admitted connections); `RouteApi::lookup`
/// ensures `r@ == route_spec(self.view(), d)`, today's `quic::route::route` contract (RFC 9000 §5.2, §10.3).
pub open spec fn route_spec(t: SpecTable, d: Seq<u8>) -> SpecRoute {
    rfc_route(d, t)
}

/// RFC 9002 §5 per path (wt-6 D5).
pub struct SpecPathRtt {
    pub latest: u64,
    pub min: u64,
    pub smoothed: u64,
    pub var: u64,
    pub has_sample: bool,
    pub first_sample_time: Option<u64>,
}

/// NewReno per path (wt-6 D8), with the slot's `epoch`, bumped by each §9.4 reset (D13).
pub struct SpecPathCc {
    pub cwnd: u64,
    pub ssthresh: u64,
    pub recovery_start: Option<u64>,
    pub bytes_in_flight: u64,
    pub ca_acked: u64,
    pub app_limited: bool,
    pub epoch: u32,
}

/// One sent-packet record (wt-6 D4): packet number, send time, path, exact on-wire size, ack-eliciting; the slot epoch
/// it was sent in (D13), whether it is a path datagram (OD6: its loss is no congestion signal) and whether an
/// acknowledged range lies just below it (D8, D10: it starts a new persistent-congestion run), and its frame
/// descriptors (D19; ruling R6, coordinator 2026-12-06: the connection's piece accounting, D10 (b), reads the frames of
/// the records the backlog holds).
pub struct SpecRecord {
    pub pn: u64,
    pub time: u64,
    pub path: PathId,
    pub size: u64,
    pub ack_eliciting: bool,
    pub epoch: u32,
    pub path_datagram: bool,
    pub acked_before: bool,
    pub frames: Seq<RecFrame>,
}

/// One batch of the recovery backlog (wt-6 D6, D18): records detected acknowledged or lost in an input call, of space
/// `space` (0 Initial, 1 Handshake, 2 1-RTT) at discard generation `gen` (D11), processed in order by `pump_backlog`,
/// `next` of them already.
pub struct SpecRecBatch {
    pub lost: bool,
    pub space: nat,
    pub gen: u32,
    pub records: Seq<SpecRecord>,
    pub next: nat,
    /// The time only packets sent after count for persistent congestion (`lot_floor`).
    pub floor: u64,
    /// The estimates when the batch was made: persistent congestion is judged by them (RFC 9002 B.8, `est_dur`).
    pub est: Map<PathId, SpecPathRtt>,
    /// The peer's max_ack_delay when a lost batch was declared (RFC 9002 B.8 judges by it, `pc_apply`); 0 of an
    /// acknowledged batch.
    pub mad: u64,
}

/// The recovery state, field names as wt-6's spec D1 (at e725e0f) gives them, with the counters D9, D11 and D18 name
/// (`space_count`, `space_gen`, `records_total`, the teardown's nodes). Per-space fields are indexed by space (0 Initial,
/// 1 Handshake, 2 1-RTT); `space_bytes[k]` maps a path slot to the bytes of space `k`'s records on it (D11). Today's
/// `Connection` holds the placeholder `Recovery` (SpecConn's `rec`); the fill QREC-* replaces it with this view.
pub struct SpecRecovery {
    pub rtt: Map<PathId, SpecPathRtt>,
    pub cc: Map<PathId, SpecPathCc>,
    pub pto_count: u32,
    pub loss_time: Seq<Option<u64>>,
    /// Per space, when its last in-flight packet was sent (RFC 9002 A.3 `time_of_last_ack_eliciting_packet`, 0 until
    /// the first and after a discard): the PTO's base (§6.2.1).
    pub last_sent: Seq<u64>,
    pub probes_owed: Seq<nat>,
    /// The space whose owed probe goes first (D7: the fired one).
    pub probe_first: Option<PacketKind>,
    pub burst_sent: u64,
    /// The most recent ACK-only packet per space: pn, time, path (D5).
    pub ack_only_last: Seq<Option<(u64, u64, PathId)>>,
    /// The next record sent in the space gets `acked_before` (D10).
    pub mark_next: Seq<bool>,
    /// Per space, when an ACK last newly acknowledged a packet of it (0: never), kept past the space's discard (RFC 9002
    /// §7.6.2 across spaces).
    pub acked_at: Seq<u64>,
    /// Per space, the latest send time of a packet of it detected acknowledged (0: none), kept past the space's discard:
    /// what a lost batch of a discarded space is judged by (`pc_due`).
    pub acked_sent: Seq<u64>,
    pub space_bytes: Seq<Map<PathId, u64>>,
    pub space_count: Seq<nat>,
    pub space_gen: Seq<u32>,
    pub records_total: nat,
    pub backlog: Seq<SpecRecBatch>,
    /// The nodes of discarded spaces' stores not yet freed (D11, D18).
    pub teardown: nat,
}

} // verus!
