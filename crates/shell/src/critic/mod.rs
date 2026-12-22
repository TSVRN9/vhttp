//! The critic of the server's statement (docs/areas, mastercheck): histories an RFC forbids that `server_ok`
//! or `master` accepts, each a proved lemma. A finding is fixed when its lemma no longer verifies; a `*_rejects` lemma then takes
//! its place. Ghost code only: nothing here runs.
use vstd::prelude::*;

pub mod account;
pub mod acks;
pub mod acts;
pub mod alert;
pub mod conns;
pub mod cost;
pub mod drops;
pub mod fixed;
pub mod frames;
pub mod goaway;
pub mod hello;
pub mod http;
pub mod keys;
pub mod master_rejects;
pub mod master_runs;
pub mod paths;
pub mod random;
pub mod runs;
pub mod silent;
pub mod timers;

#[cfg(verus_keep_ghost)]
use loader::load::names::covers;
#[cfg(verus_keep_ghost)]
use crate::compose::explained;
#[cfg(verus_keep_ghost)]
use crate::master::{Act, Fr, Life};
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
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_poll_transmit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::critic as conn;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::lifecycle::Lifecycle;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use h3::message::{SpecRequest, SpecResponse};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_pump;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_next_req, SendError};
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::receive_mid_kp;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{receive_step, respond_step, send_body_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;

verus! {

/// Every open finding, called: each branch is the finding's own premise, so none is vacuous for want of a caller. The
/// good run (`runs`) is called here too.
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
    x: (u64, SpecRequest, PathId, SpecQuicServer, Seq<AppEvent>, SpecKeyPair, (Seq<u8>, Seq<u8>)),
    mids: (SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer, SpecQuicServer),
    y: (SpecConn, SpecConn, usize, Seq<SpecPlain>, Option<(u64, SpecPlain)>, Seq<u8>, Lifecycle, SpecOutDatagram, (int, int)),
    z: (Result<usize, SendError>, Result<(), SendError>, SpecResponse),
    w: (Life, Seq<Act>, (int, int), (u64, u64), Seq<Fr>, SpecOutPacket, (Seq<u8>, Seq<u8>)),
) {
    account::lemma_account_findings(h, cfg, w.0, w.1, w.2, w.3, w.4, w.5, w.6);
    lemma_open_slot_findings(v, c, x.0, x.1, d, from, now, rnd, x.2, x.3, x.4, mids, x.5, x.6, z);
    lemma_open_conn_findings(y.0, y.1, x.2, y.2, y.3, y.4, now, y.5, y.6, y.7, y.8);
    if silent::mute(h, cfg) && silent::no_vn(h, route_empty()) {
        silent::lemma_silent_deaf(h, cfg);
        if d.len() <= MAX_RECV && g.len() > 0 && silent::drew(g, 0) && !(route_spec(route_empty(), d) is VersionNegotiation) && frames::untokened(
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
    if route_spec(v.route, d) is NewInitial && v.slots == Map::<ConnId, SpecSlot>::empty() && frames::untokened(v.cfg, d, from, now) {
        frames::lemma_every_initial_refused(v, d, from, now, rnd);
    }
    if frames::timed(v, c, now, rnd, t) {
        frames::lemma_timer_unwinds(v, c, now, rnd, t, 0, 0, 0);
    }
    if d.len() == 241 {
        hello::lemma_good_first_packet(cfg, now, Seq::empty(), from, d);
        if d[0] != tls::codes::HT_CLIENT_HELLO && y.5.len() == crate::io::RAND_POOL && quic::tp::server_tp_wf(
            alert::b_params(cfg, y.5, hello::a_dcid()),
        ) {
            alert::lemma_good_alert(cfg, now, y.5, from, d);
        }
    }
    cost::lemma_turn_bound_is_a_constant();
    if d.len() <= MAX_RECV && g.len() <= MAX_POLLS * MAX_DATAGRAM {
        cost::lemma_quadratic_turn_fits(d.len(), g.len(), v.size);
    }
}

/// `lemma_open_findings` for a slot's relations (MC-10, MC-12 to MC-17, MC-27, MC-28).
proof fn lemma_open_slot_findings(
    s: SpecServer,
    c: ConnId,
    id: u64,
    req: SpecRequest,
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
    a: (Result<usize, SendError>, Result<(), SendError>, SpecResponse),
) {
    if a.0 is Ok && send_body_step(s.slots[c].q, id, d, true, new, ev, a.0) {
        http::lemma_body_forgets_requests(s.slots[c].q, id, d, true, new, ev, a.0);
    }
    if h3s_step_pump(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev) {
        http::lemma_pump_swaps_queue(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev, Seq::empty(), new.h3s.held);
    }
    if conns::open_slot(s, c) {
        if respond_step(s.slots[c].q, id, a.2, true, new, ev, a.1) && h3s_next_req(s.slots[c].q.h3s, id) && a.1 is Ok && s.slots[c].q.h3s.held.contains_key(id)
            && covers(cert_names(s.cfg), s.slots[c].q.h3s.held[id].authority) {
            http::lemma_any_response_answers(s, c, id, a.2, true, new, ev, a.1);
        }
        let q = s.slots[c].q;
        conns::lemma_requests_forgotten(s, c);
        conns::lemma_transmit_sends_nothing(s, c, now);
        if q.h3s.held.contains_key(id) {
            conns::lemma_request_forged(s, c, id, req);
        }
        if route_spec(s.route, d) == SpecRoute::Reset(c) && d.len() <= MAX_RECV {
            conns::lemma_reset_swaps_keys(s, c, d, from, now, rnd, new.tls, new.keys);
        }
        if receive_step(q, d, path, now, rnd, new, ev) && new.v_conn_spec().v_phase_spec() is Open {
            keys::lemma_receive_any_tls(q, d, path, now, rnd, new, ev, q.tls, new.keys);
            if receive_mid_kp(q, d, path, now, rnd, new, ev, mids.0, mids.1, mids.2, mids.3, mids.4) && mids.4.kp is None
                && new.keys.len() == 3 {
                keys::lemma_receive_any_one_rtt_keys(q, d, path, now, rnd, new, ev, mids, k, sec);
            }
        }
    }
}

/// `lemma_open_findings` for the connection's relations (MC-18 to MC-20, MC-29).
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
    dg: SpecOutDatagram,
    at: (int, int),
) {
    if conn_step_poll_transmit(old, new, now, Some(dg)) && 0 <= at.0 < dg.packets.len() && 0 <= at.1
        < dg.packets[at.0].frames.len() && conn::tells(dg.packets[at.0].frames[at.1], rand) {
        conn::lemma_poll_sends_other_bytes(old, new, now, dg, at.0, at.1, rand);
    }
    if conn_step_poll_transmit(old, new, now, None) && lc.phase_spec() is Closed && old.v_phase_spec() is Open {
        conn::lemma_poll_closes_silently(old, new, now, lc);
    }
    if conn_step_on_datagram(old, new, path, len, packets, error, now, rand) {
        conn::lemma_datagram_rewinds_numbers(old, new, path, len, packets, error, now, rand, old.spaces.sent_1);
        if packets.len() > 0 && old.v_phase_spec() is Open && !(lc.phase_spec() is Open) {
            conn::lemma_datagram_closes(old, new, path, len, packets, error, now, rand, lc);
        }
    }
}

} // verus!
