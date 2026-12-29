//! Loss recovery's acts of a life wherever its client is (row mm-rec-paths; docs/areas/cl-recpaths.md): what each path of the connection
//! keeps (`paths_told`), and the clauses of `act_ok` that are proved of every life, one conjunct each.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::same_window;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_init;
use quic::api_spec::conn_api::SpecPathCc;
use crate::home_fits::{none_kept, takes_reserve, weighs_any};
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, BURST};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
use quic::api_spec::ld_run::LdState;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// One path
// =====================================================================================================================

/// The window state of `c` and `d`, their epochs aside: recovery starts an epoch at each `Reset` of a path, the acts' window stays in
/// epoch 0 and leaves out what was sent before the reset by `too_old`.
pub open spec fn same_cwnd(c: SpecPathCc, d: SpecPathCc) -> bool {
    c.cwnd == d.cwnd && c.ssthresh == d.ssthresh && c.recovery_start == d.recovery_start && c.ca_acked == d.ca_acked
}

/// Recovery's state `s` has of its path `q`, to the client's address `to`, what the acts `a` say of that address: the round trip (RFC 9002
/// §5), the window (§7), and the bytes in flight (B.2). RFC 9000 §9.4 resets both when the address is confirmed, as `rtt` and `cc` do.
pub open spec fn path_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, q: PathId, to: Addr) -> bool {
    &&& s.v.rtt.contains_key(q) && s.v.cc.contains_key(q)
    &&& s.v.rtt[q] == rtt(h, cfg, l, a, to)
    &&& same_cwnd(cc(h, a, to), s.v.cc[q])
    &&& flight_bytes(h, cfg, l, a, to) == s.v.cc[q].bytes_in_flight
}

/// An address that the connection has no path to: nothing was measured of it, its window is the initial one, and nothing is in flight
/// there.
pub open spec fn path_unmet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    &&& rtt(h, cfg, l, a, to) == rtt_init()
    &&& same_window(cc(h, a, to), cc_init(0))
    &&& flight_bytes(h, cfg, l, a, to) == 0
}

/// The per-path invariant of a view: `m` is the slot's table of addresses, `s` the connection's recovery state (`ld.now_state()`), `a` the
/// whole acts of its life up to the view. The lemmas of rows mm-rec-paths take it as a premise; what proves it of a life may ask that no
/// path's list of challenges overflowed (row mm-past-full).
pub open spec fn paths_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& crate::slot_paths::addrs_apart(m)
    &&& forall|q: PathId| #[trigger] m.contains_key(q) ==> path_told(h, cfg, l, a, s, path_slot(q), m[q])
    &&& forall|to: Addr| !m.contains_value(to) ==> #[trigger] path_unmet(h, cfg, l, a, to)
}

// =====================================================================================================================
// The conjuncts, of every life
// =====================================================================================================================

/// Every datagram with a packet in flight is within the burst limit, or is the probe of a PTO (RFC 9002 §7.7).
pub open spec fn burst_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
        ==> burst(h, cfg, l, l.acts.take(i), false) + ps_flight(ps) <= BURST || probes(h, l.acts.take(i)) > 0 && can_probe(ps))
}

/// Before every datagram with a packet in flight the controller has taken every loss (RFC 9002 B.8), unless the datagram is the probe of
/// a PTO, or may take of the records kept for probes (row mm-rec-paths).
pub open spec fn lost_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
        ==> none_kept(h, cfg, l, l.acts.take(i)) || takes_reserve(ps) || probes(h, l.acts.take(i)) > 0 && can_probe(ps))
}

/// The controller takes only a packet that left, counts, was decided and waits, and grows the window only for one of a space in use.
pub open spec fn counts_right(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Counted { k, pn, grow } ==> to_count(h, cfg, l, l.acts.take(i), k, pn, grow))
}

} // verus!
