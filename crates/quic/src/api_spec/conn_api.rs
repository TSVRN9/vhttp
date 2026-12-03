//! The rest of quic's API-level specs (SC-3): `next_timeout`'s relation, the route view and `route_spec`, and the
//! recovery view `SpecRecovery` that `RecoveryApi` (Task 20) is stated over.
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
// (all spec fns: imported under verus_keep_ghost below)
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
#[allow(unused_imports)]
use crate::conn::{later};
use crate::datagram::PathId;
use crate::route::{SpecRoute, SpecTable};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
#[allow(unused_imports)]
use crate::route::{rfc_route};

verus! {

/// `next_timeout`'s result for `c`, as `Connection::next_timeout` ensures it today: it covers every deadline
/// `on_timeout` and `poll_transmit` act on, and is later than any `now` every timer is later than. (A functional
/// `next_timeout_spec`, the minimum of the terms, is Task 20's call: today's contract is this relation.)
pub open spec fn next_timeout_ok(c: SpecConn, r: Option<u64>) -> bool {
    &&& c.v_timers_cover(r)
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

/// NewReno per path (wt-6 D8).
pub struct SpecPathCc {
    pub cwnd: u64,
    pub ssthresh: u64,
    pub recovery_start: Option<u64>,
    pub bytes_in_flight: u64,
    pub ca_acked: u64,
    pub app_limited: bool,
}

/// One sent-packet record (wt-6 D4): packet number, send time, path, exact on-wire size, ack-eliciting.
pub struct SpecRecord {
    pub pn: u64,
    pub time: u64,
    pub path: PathId,
    pub size: u64,
    pub ack_eliciting: bool,
}

/// One batch of the recovery backlog (wt-6 D6, D18): records detected acknowledged or lost in an input call,
/// processed by `pump_backlog`.
pub struct SpecRecBatch {
    pub lost: bool,
    pub space: nat,
    pub records: Seq<SpecRecord>,
}

/// The recovery state, field names as wt-6's spec D1 (at e725e0f) gives them; per-space fields are indexed by space
/// (0 Initial, 1 Handshake, 2 1-RTT). Today's `Connection` holds the placeholder `Recovery` (SpecConn's `rec`);
/// the fill QREC-* replaces it with this view.
pub struct SpecRecovery {
    pub rtt: Map<PathId, SpecPathRtt>,
    pub cc: Map<PathId, SpecPathCc>,
    pub pto_count: u32,
    pub loss_time: Seq<Option<u64>>,
    pub probes_owed: Seq<nat>,
    pub probe_first: bool,
    pub burst_sent: u64,
    /// The most recent ACK-only packet per space: pn, time, path (D5).
    pub ack_only_last: Seq<Option<(u64, u64, PathId)>>,
    pub mark_next: Seq<u64>,
    pub space_bytes: Seq<u64>,
    pub backlog: Seq<SpecRecBatch>,
}

} // verus!
