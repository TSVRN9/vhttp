//! When a probe timeout expires (`master::pto_at`; RFC 9002 §6.2.1, A.8), of a connection that may have several paths: what
//! `home_pto::lemma_pto_is` has of a client with one address (row mm-rec-paths, docs/areas/cl-recpaths.md). The period is the round
//! trip's of the path the connection is on.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_pto::{probing, unhurried};
use crate::home_wait::{waits, waits_in};
use crate::master::*;
use crate::paths_fated::{aloft_at, aloft_tab, of_tab, rec_at};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::{past, timed, timed_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use vstd::arithmetic::power2::pow2;

verus! {

/// When the probe timeout of `k` expires by recovery's state on path `w`: the last packet's time and the period, backed off.
pub open spec fn probe_on(s: LdState, k: PacketKind, mad: u64, w: PathId) -> int {
    s.v.last_sent[sp(k)] + rtt_base(s.v.rtt[w], mad, k) * pow2(s.v.pto_count as nat)
}

/// What a view says of an open slot's life `l` with the whole acts `a`, of its recovery `r` and its table `m`, `w` the path it is on.
#[verifier::opaque]
pub open spec fn pto_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, w: PathId) -> bool {
    let s = r.now_state();
    &&& ld_ok(r) && timed(s)
    // the road: the path recovery takes for the current one is to where the acts have the connection
    &&& m.contains_key(w) && m[w] == current_path(h, cfg, l, a)
    &&& s.v.rtt[w] == rtt(h, cfg, l, a, m[w])
    &&& s.v.pto_count == pto_count(h, cfg, l, a)
    &&& waits(h, cfg, l, a, s)
    &&& numbers_rise(h, Life { acts: a, ..l })
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(s, k)
    &&& s.la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, a)
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && ((#[trigger] pkts(h, a)[i]).counts || pkts(h, a)[i].eliciting) ==> pkts(h, a)[i].counts && pkts(h, a)[i].eliciting
}

/// In each space in use, the records in flight are the tracked packets that are outstanding.
pub open spec fn flight_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind) -> bool {
    aloft_tab(h, a, k, r.now_state(), m, |x: Pkt| outstanding(h, cfg, l, a, x))
}

} // verus!
