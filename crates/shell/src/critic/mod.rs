//! The critic of the server's statement (docs/areas, mastercheck): histories an RFC forbids that `server_ok`
//! or `master` accepts, each a proved lemma. A finding is fixed when its lemma no longer verifies; a `*_rejects` lemma then takes
//! its place. Ghost code only: nothing here runs.
use vstd::prelude::*;

pub mod account;
pub mod acks;
pub mod acts;
pub mod alert;
pub mod busy;
pub mod conns;
pub mod cost;
pub mod drops;
pub mod fixed;
pub mod frames;
pub mod get;
pub mod goaway;
pub mod goodbye;
pub mod hello;
pub mod http;
pub mod idlimit;
pub mod keys;
pub mod master_rejects;
pub mod master_runs;
pub mod outgoing;
pub mod paths;
pub mod random;
pub mod rtt;
pub mod runs;
pub mod silent;
pub mod stuck;
pub mod timers;

#[cfg(verus_keep_ghost)]
use crate::compose::explained;
#[cfg(verus_keep_ghost)]
use crate::master::{Act, Life};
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
use quic::api_spec::conn_step::conn_step_on_datagram;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::critic as conn;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::Lifecycle;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_pump;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::receive_mid_kp;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::receive_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;

verus! {

/// Every open finding, called: each branch is the finding's own premise, so none is vacuous for want of a caller. The
/// good runs (`runs`, `get`) are called here too.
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
    x: (u64, PathId, SpecQuicServer, Seq<AppEvent>, SpecKeyPair, (Seq<u8>, Seq<u8>)),
    mids: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer),
    y: (SpecConn, SpecConn, usize, Seq<SpecPlain>, Option<(u64, SpecPlain)>, Seq<u8>, Lifecycle),
    w: (Life, Seq<Act>, (int, int), (u64, u64), SpecOutPacket, Life),
    r: get::run::Run,
) {
    if get::calm::good_run(r) && get::built::sized(r) && get::built::wired_up(r) {
        get::built::lemma_good_get_wire(r);
    }
    if get::run::roomy_run(r) && get::run::tls_good(r) && get::run::events_good(r) && !r.short && r.req == get::http::get_bytes() && r.resp
        == get::http::page_bytes() && loader::load::names::covers(cert_names(r.cfg), seq![0x61u8]) && get::built::sized(r) && get::built::wired_up(r) {
        get::built::lemma_good_get_page(r);
    }
    if busy::never_idle(h) && busy::ignored(h, cfg, w.0, c) && forall|m: int|
        0 <= m && m + crate::master::stall_turns() < crate::master::clocks(h).len() ==> #[trigger] busy::hears(h, w.0, m) {
        busy::lemma_never_answered(h, cfg, Seq::empty().push(w.0), 0, c);
    }
    if crate::master::tick_of(h, w.2.0) < w.2.1 < w.2.0 && busy::used_later(h, Seq::empty().push(w.0), w.2.1) {
        busy::lemma_excused_later(h, cfg, Seq::empty().push(w.0), w.2.0, w.2.1);
    }
    account::lemma_account_findings(h, cfg, w.0, w.1, w.2, w.3, w.4, w.5, from);
    lemma_open_slot_findings(v, t, c, d, from, now, rnd, x.1, x.2, x.3, mids, x.4, x.5);
    lemma_open_conn_findings(y.0, y.1, x.1, y.2, y.3, y.4, now, y.5, y.6);
    if silent::mute(h, cfg) && silent::no_vn(h, route_empty()) {
        silent::lemma_silent_deaf(h, cfg);
        if d.len() <= MAX_RECV && g.len() > 0 && silent::drew(g, 0) && !(route_spec(route_empty(), d) is VersionNegotiation) && frames::refusable(
            cfg,
            d,
            from,
            if now > silent::clock_after(h) { now } else { silent::clock_after(h) },
        ) {
            silent::lemma_silent_turn(h, cfg, now, g[0]->Rand_bytes, d, from);
        }
    }
    if explained(v, run, units) && v.slots.dom().len() <= MAX_CONNS && forall|i: int|
        0 <= i < g.len() ==> #[trigger] silent::unheard(v, g, i) {
        let _ = silent::lemma_stop_dead(v, run, units, g);
    }
    if d.len() == crate::io::RAND_POOL {
        runs::lemma_good_vn(cfg, now, d, from, true);
    }
    master_runs::lemma_master_good_vn(cfg, now, d, from, true);
    if frames::timed(v, c, now, rnd, t) {
        frames::lemma_timer_unwinds(v, c, now, rnd, t, 0, 0, 0);
    }
    if d.len() == 241 {
        hello::lemma_good_first_packet(cfg, now, Seq::empty(), from, d);
        if d[0] != tls::codes::HT_CLIENT_HELLO && y.5.len() == crate::io::RAND_POOL && quic::tp::server_tp_wf(
            alert::b_params(cfg, y.5, hello::a_dcid()),
        ) {
            alert::lemma_good_alert(cfg, now, y.5, from, d);
            if goodbye::long_enough(now, x.0) {
                goodbye::lemma_good_end(cfg, now, x.0, y.5, from, d);
            }
        }
    }
    cost::lemma_turn_bound_is_a_constant();
    if d.len() <= MAX_RECV && g.len() <= MAX_POLLS * MAX_DATAGRAM {
        cost::lemma_quadratic_turn_fits(d.len(), g.len(), v.size);
    }
}

/// `lemma_open_findings` for a slot's relations (MC-14 to MC-17, MC-28).
proof fn lemma_open_slot_findings(
    s: SpecServer,
    t: SpecServer,
    c: ConnId,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    path: PathId,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    mids: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer),
    k: SpecKeyPair,
    sec: (Seq<u8>, Seq<u8>),
) {
    if h3s_step_pump(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev) {
        http::lemma_pump_swaps_queue(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev, Seq::empty(), new.h3s.held);
    }
    if s.slots.contains_key(c) && route_spec(s.route, d) == SpecRoute::Reset(c) && dispatch_ok(s, d, from, now, rnd, t) && conns::rekeyed(
        t.slots[c].q,
        s.slots[c].q,
        new.keys,
    ).v_one_rtt_forgotten() {
        conns::lemma_reset_swaps_keys(s, c, d, from, now, rnd, t, new.keys);
    }
    if conns::open_slot(s, c) {
        let q = s.slots[c].q;
        conns::lemma_transmit_sends_nothing(s, c, now);
        if receive_step(q, d, path, now, rnd, new, ev) && new.v_conn_spec().v_phase_spec() is Open {
            keys::lemma_receive_any_tls(q, d, path, now, rnd, new, ev, q.tls, new.keys);
            if receive_mid_kp(q, d, path, now, rnd, new, ev, mids.0, mids.1, mids.2, mids.3, mids.4) && mids.4.kp is None
                && new.keys.len() == 3 {
                keys::lemma_receive_any_one_rtt_keys(q, d, path, now, rnd, new, ev, mids, k, sec);
            }
        }
    }
}

/// `lemma_open_findings` for the connection's relations (MC-19, MC-20).
proof fn lemma_open_conn_findings(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    lc: Lifecycle,
) {
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        conn::lemma_datagram_rewinds_numbers(old, new, path, len, packets, error, now, rand, old.spaces.sent_1);
        if packets.len() > 0 && old.v_phase_spec() is Open && !(lc.phase_spec() is Open) && !(lc.phase_spec() is Closed) {
            conn::lemma_datagram_closes(old, new, path, len, packets, error, now, rand, lc);
        }
    }
}

} // verus!
