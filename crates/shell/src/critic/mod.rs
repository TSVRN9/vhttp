//! The critic of the server's statement (docs/areas, mastercheck): histories an RFC forbids that `server_ok`
//! or `master` accepts, each a proved lemma. A finding is fixed when its lemma no longer verifies; a `*_rejects` lemma then takes
//! its place. Ghost code only: nothing here runs.
use vstd::prelude::*;

pub mod account;
pub mod acks;
pub mod acts;
pub mod alert;
pub mod asked;
pub mod answers;
pub mod amp;
pub mod begun;
pub mod busy;
pub mod caused;
pub mod clauses;
pub mod closed;
pub mod closes;
pub mod closes_lawful;
pub mod conns;
pub mod cost;
pub mod cut;
#[cfg(verus_keep_ghost)]
pub mod cut_short;
pub mod decided;
pub mod debt;
pub mod drops;
pub mod ended;
pub mod ends;
pub mod exact;
pub mod first;
pub mod timely;
pub mod refused;
pub mod fixed;
pub mod frames;
pub mod get;
pub mod goaway;
pub mod gone;
pub mod goodbye;
pub mod held;
pub mod hello;
pub mod homes;
pub mod http;
pub mod idlimit;
pub mod keys;
pub mod lawful;
#[cfg(verus_keep_ghost)]
pub mod left;
pub mod master_rejects;
pub mod received;
#[cfg(verus_keep_ghost)]
pub mod met;
#[cfg(verus_keep_ghost)]
pub mod refusals;
pub mod master_runs;
pub mod causes;
pub mod credit;
pub mod held_bytes;
pub mod id_nums;
pub mod numbers;
#[cfg(verus_keep_ghost)]
pub mod roads;
pub mod room;
pub mod sealed;
pub mod spent;
pub mod shut;
pub mod outgoing;
pub mod paths;
pub mod peak;
#[cfg(verus_keep_ghost)]
pub mod premises;
pub mod random;
#[cfg(verus_keep_ghost)]
pub mod rested;
#[cfg(verus_keep_ghost)]
pub mod client_reset;
pub mod reads;
pub mod owed;
pub mod sourced;
pub mod spoken;
pub mod retry;
pub mod retried;
pub mod retry_run;
pub mod rtt;
pub mod runs;
pub mod settled;
pub mod silent;
pub mod rests;
pub mod rests_begun;
pub mod rests_sent;
pub mod silences;
pub mod rests_wake;
pub mod slept;
pub mod stuck;
pub mod theirs;
pub mod timers;
pub mod used;

#[cfg(verus_keep_ghost)]
use crate::compose::explained;
#[cfg(verus_keep_ghost)]
use crate::master::{all_through, clocks, ev_peer, frames_in, high, one_rtt_at, times_in, too_small, was_replied, Act, Life, Res};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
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
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_pump;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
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
    x: (u64, PathId, SpecQuicServer, Seq<AppEvent>, SpecKeyPair),
    y: (SpecConn, SpecConn, usize, Seq<SpecPlain>, Option<(u64, SpecPlain)>, Seq<u8>, PacketKind),
    w: (Life, Seq<Act>, (int, int), (u64, u64), SpecOutPacket, Life),
    r: get::run::Run,
) {
    if get::calm::good_run(r) && get::built::sized(r) && get::built::wired_up(r) {
        get::probe::lemma_good_pto(r);
        if r.upd && get::lost::waited(r) {
            get::built::lemma_good_get_updated(r);
        }
        if r.asked is Some && get::lost::waited(r) {
            get::built::lemma_good_get_retried(r);
        }
        if get::run::lossy(r) && r.t3 + 5 * get::idle::slowest(r) + quic::api::recovery::K_GRANULARITY_US + r.tp.max_ack_delay * 1000 <= r.t4 && r.w4
            == quic::protect::rfc_protect_g(get::run::o_again(r), get::run::late_keys(r).tx, r.upd) {
            get::built::lemma_good_get_resent(r);
        }
    }
    if get::run::roomy_run(r) && get::run::tls_good(r) && get::run::events_good(r) && !r.short && r.req == get::http::get_bytes() && r.resp
        == get::http::page_bytes() && loader::load::names::covers(cert_names(r.cfg), seq![0x61u8]) && get::built::sized(r) && get::built::wired_up(r) && get::lost::waited(r) {
        get::built::lemma_good_get_page(r);
    }
    lemma_open_life_findings(h, cfg, from, now, y.6, w);
    lemma_open_slot_findings(v, t, c, d, from, now, rnd, x.1, x.2, x.3, x.4);
    lemma_conn_findings_refused(y.0, y.1, x.1, y.2, y.3, y.4, now, y.5, y.6);
    if silent::mute(h, cfg) && silent::asks_nothing(h, route_empty()) {
        silent::lemma_silent_deaf(h, cfg);
        if now < u64::MAX && d.len() <= MAX_RECV && g.len() > 0 && silent::drew(g, 0) && !(route_spec(route_empty(), d) is VersionNegotiation) && quic::stateless::rfc_reset_dcid(d) is None && frames::refusable(
            cfg,
            d,
            from,
            if now > silent::clock_after(h) { now } else { silent::clock_after(h) },
        ) {
            silent::lemma_silent_turn(h, cfg, now, g[0]->Rand_bytes, d, from);
        }
    }
    if explained(v, run, units) && v.slots.dom().len() <= MAX_CONNS && crate::dropped::slots_sound(v) && crate::theorem::routes_held(v) && crate::theorem::tokens_synced(v) && forall|i: int|
        0 <= i < g.len() ==> #[trigger] silent::unheard(v, g, i) {
        let _ = silent::lemma_stop_dead(v, run, units, g);
    }
    lemma_open_run_findings(cfg, v, g, d, from, now, rnd, t, c, x.0, y.5);
}

/// `lemma_open_findings` for what a life did (redteam4's findings and the account's).
proof fn lemma_open_life_findings(
    h: Seq<Ev>,
    cfg: SpecConfig,
    from: Addr,
    now: u64,
    k: PacketKind,
    w: (Life, Seq<Act>, (int, int), (u64, u64), SpecOutPacket, Life),
) {
    // redteam4's findings
    let id = w.3.0;
    let rejected = SpecFrame::StopSending { stream_id: id, error_code: h3::codes::H3_REQUEST_REJECTED };
    if was_replied(w.1, id) {
        asked::lemma_rejected_after_reply_rejects(h, cfg, w.0, w.1, Seq::empty(), k, w.3.1, from, id, 0u64);
    }
    if id % 4 == 0 && !all_through(h, w.1, id) && times_in(frames_in(h, w.1), rejected) > 0 && high(Seq::empty(), id) == 0 {
        asked::lemma_rejected_stop_cancelled(h, cfg, w.0, w.1, Seq::empty(), k, w.3.1, from, id, 0u64);
    }
    let reset = |code: u64| SpecFrame::ResetStream { stream_id: id, error_code: code, final_size: 0 };
    if w.0.acts == seq![Act::Sent { at: 0, ps: seq![w.4], gens: seq![0nat] }, Act::Reply { id }] && w.4.frames == seq![reset(h3::codes::H3_REQUEST_REJECTED)] {
        assert(w.0.acts[1] == (Act::Reply { id }));
        asked::lemma_rejected_and_replied_rejects(h, cfg, seq![w.0], 0, 0, 0, 0, id, 0);
    }
    if w.0.acts == seq![Act::Reply { id }, Act::Sent { at: 0, ps: seq![w.4], gens: seq![0nat] }] && w.4.frames == seq![reset(h3::codes::H3_REQUEST_CANCELLED)] {
        asked::lemma_replied_reset_kept(w.0, id, h3::codes::H3_REQUEST_CANCELLED, 0, 0, w.4, seq![0nat]);
    }
    if one_rtt_at(w.0.acts, 0, 0) && one_rtt_at(w.0.acts, 0, 1) && w.0.acts[0]->Sent_ps[0].dcid == w.0.acts[0]->Sent_ps[1].dcid && w.0.acts[0]->Sent_ps[0].spin
        != w.0.acts[0]->Sent_ps[1].spin {
        asked::lemma_reflected_spin_rejects(h, cfg, seq![w.0], 0, 0, 0, 0, 1);
    }
    if w.0.acts == seq![Act::Sent { at: 0, ps: seq![w.4], gens: seq![0nat] }] {
        asked::lemma_ids_spin_apart(w.0, 0, seq![w.4], seq![0nat]);
    }
    if too_small(h, cfg, w.0, w.1, from) {
        asked::lemma_small_path_ping(h, cfg, w.0, w.1, Seq::empty(), k, w.3.1, from);
    }
    asked::lemma_idle_turns(h, Res { conns: Seq::empty(), mem: 0, steps: Seq::new(clocks(h).len(), |i: int| 0nat), asked: Seq::empty(), boot: 0 });
    debt::lemma_forgeries_finding(h, cfg, w.0, w.1, Some(now), k);
    account::lemma_account_findings(h, cfg, w.0, w.1, w.2, w.3, w.4, w.5, from);
    cut_short::lemma_lawful_ends(h, cfg, w.0, w.1, w.2.0, w.2.1, w.3.0, h.len() - 1, seq![w.4], seq![0nat]);
}

/// `lemma_open_findings` for the runs of one datagram or timer (MC-22, MC-29 and the good runs).
proof fn lemma_open_run_findings(
    cfg: SpecConfig,
    v: SpecServer,
    g: Seq<Ev>,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    t: SpecServer,
    c: ConnId,
    x0: u64,
    rand: Seq<u8>,
) {
    if d.len() == crate::io::RAND_DRAW && now < u64::MAX {
        runs::lemma_good_vn(cfg, now, d, from, true);
    }
    if now < u64::MAX {
        master_runs::lemma_master_good_vn(cfg, now, d, from, true);
    }
    if now < u64::MAX && rand.len() == crate::io::RAND_POOL && retry_run::first_initial(d, rand) {
        retry_run::lemma_master_good_retry(cfg, now, rand, from, true, d);
    }
    if frames::timed(v, c, now, rnd, t) {
        frames::lemma_timer_unwinds(v, c, now, rnd, t, 0, 0, 0);
    }
    if d.len() == 241 && now < u64::MAX {
        hello::lemma_good_first_packet(cfg, now, Seq::empty(), from, d);
        if rand.subrange(0, 8) != hello::a_dcid() {
            retry_run::lemma_a_is_first(d, rand);
        }
        if d[0] != tls::codes::HT_CLIENT_HELLO && rand.len() == crate::io::RAND_POOL && quic::tp::server_tp_wf(
            alert::b_params(cfg, rand, hello::a_dcid()),
        ) {
            alert::lemma_good_alert(cfg, now, rand, from, d);
            if goodbye::long_enough(now, x0) {
                goodbye::lemma_good_end(cfg, now, x0, rand, from, d);
            }
        }
    }
    cost::lemma_turn_bound_is_a_constant();
    if d.len() <= MAX_RECV && g.len() <= MAX_POLLS * MAX_DATAGRAM {
        cost::lemma_quadratic_turn_fits(d.len(), g.len(), v.size);
    }
}

/// `lemma_open_findings` for a slot's relations (MC-14, MC-16, MC-28).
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
    k: SpecKeyPair,
) {
    if h3s_step_pump(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev) {
        http::lemma_pump_swaps_queue(s.slots[c].q.h3s, new.h3s, Seq::empty(), ev, Seq::empty(), new.h3s.held);
    }
    if s.slots.contains_key(c) && shell_route(s, d, from) == SpecRoute::Reset(c) && dispatch_ok(s, d, from, now, rnd, t) && conns::rekeyed(
        t.slots[c].q,
        s.slots[c].q,
        new.keys,
    ).v_one_rtt_forgotten() {
        conns::lemma_reset_swaps_keys(s, c, d, from, now, rnd, t, new.keys);
    }
    if conns::open_slot(s, c) {
        let q = s.slots[c].q;
        if receive_step(q, d, path, now, rnd, new, ev) && new.v_conn_spec().v_phase_spec() is Open && new.keys.len() == 3 {
            keys::lemma_receive_any_handshake_keys(q, d, path, now, rnd, new, ev, new.keys.update(1, Some(k)));
        }
    }
}

/// MC-19, MC-20 and what comes after the end, which a datagram's step refuses.
proof fn lemma_conn_findings_refused(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    k: PacketKind,
) {
    if new.v_sent(k).next_pn_spec() != old.v_sent(k).next_pn_spec() {
        conn::lemma_datagram_renumbers_rejects(old, new, path, len, packets, error, now, rand, k);
    }
    if old.v_phase_spec() is Open && new.v_phase_spec() is Draining && (forall|i: int, j: int|
        0 <= i < packets.len() && 0 <= j < packets[i].frames.len() ==> !((#[trigger] packets[i].frames[j]) is ConnectionClose)
            && !(packets[i].frames[j] is NewConnectionId)) {
        conn::lemma_datagram_drains_rejects(old, new, path, len, packets, error, now, rand);
    }
    let i = choose|i: int| old.rx_log.len() <= i < new.rx_log.len() && #[trigger] quic::rfc_conn::pkt_closes(new.rx_log[i]);
    if old.rx_log.len() <= i < new.rx_log.len() - 1 && quic::rfc_conn::pkt_closes(new.rx_log[i]) {
        conn::lemma_datagram_after_close_rejects(old, new, path, len, packets, error, now, rand, i);
    }
    if !(old.v_phase_spec() is Open) && new.rx_log != old.rx_log {
        conn::lemma_datagram_when_ended_rejects(old, new, path, len, packets, error, now, rand);
    }
}

} // verus!
