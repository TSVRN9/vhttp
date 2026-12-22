//! The critic of the server's statement (docs/areas/cl-mastercheck.md): histories an RFC forbids that `server_ok`
//! accepts, each a proved lemma. A finding is fixed when its lemma no longer verifies; a `*_rejects` lemma then takes
//! its place. Ghost code only: nothing here runs.
use vstd::prelude::*;

pub mod conns;
pub mod cost;
pub mod frames;
pub mod keys;
pub mod silent;

#[cfg(verus_keep_ghost)]
use crate::compose::explained;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::datagram::{PathId, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;

verus! {

/// Every open finding, called: each branch is the finding's own premise, so none is vacuous for want of a caller.
pub proof fn lemma_open_findings(
    h: Seq<Ev>,
    cfg: SpecConfig,
    v: SpecServer,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    g: Seq<Ev>,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    t: SpecServer,
    c: ConnId,
    a: Map<PathId, Addr>,
) {
    if silent::mute(h, cfg) {
        silent::lemma_silent_mute(h, cfg);
        if silent::no_vn(h, route_empty()) {
            silent::lemma_silent_deaf(h, cfg);
            if d.len() <= MAX_RECV && !(route_spec(route_empty(), d) is VersionNegotiation) {
                silent::lemma_silent_turn(h, cfg, now, silent::zeros(), d, from);
            }
        }
    }
    if explained(v, run, units) && v.slots.dom().len() <= MAX_CONNS && forall|i: int|
        0 <= i < g.len() ==> #[trigger] silent::unheard(v, g, i) {
        let _ = silent::lemma_stop_dead(v, run, units, g);
    }
    silent::lemma_time_is_free(cfg, from);
    frames::lemma_clock_runs_back(cfg, from);
    if route_spec(v.route, d) is NewInitial && v.slots == Map::<ConnId, SpecSlot>::empty() {
        frames::lemma_every_initial_refused(v, d, from, now, rnd);
    }
    if frames::timed(v, c, now, rnd, t) {
        frames::lemma_timer_readdresses(v, c, now, rnd, t, a);
        frames::lemma_timer_unwinds(v, c, now, rnd, t, 0, Seq::empty(), 0, 0, 0);
    }
    cost::lemma_turn_bound_is_a_constant();
    if d.len() <= MAX_RECV && g.len() <= MAX_POLLS * MAX_DATAGRAM {
        cost::lemma_quadratic_turn_fits(d.len(), g.len(), v.size);
    }
}

} // verus!
