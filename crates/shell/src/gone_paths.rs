//! `master::gone_kept` of the server's own lives whatever addresses the client used (`lemma_paths_kept`), from what the views tell of
//! the paths: `rtts_told`, `ends_road` and `never_held`. All three hold of a client at one address; over several paths they are the
//! walk's to give (docs/areas/cl-recpaths5.md). How long a connection is kept is counted from the view that ended it (`end_of`), where
//! the server's probe timeout is the longest of its paths': no path at the end plays a part.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::client_reset::lemma_view_told;
use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_lift::*;
use crate::gone_moved::*;
use crate::gone_tied::*;
use crate::gone_told::*;
use crate::gone_waited::*;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
use crate::gone_pn::numbers_out;
use crate::heard::*;
use crate::home_fired::lemma_viewed_count;
use crate::home_full::{goes_on, puts_all};
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_polls_woven, lemma_unit_at, poll_added};
use crate::home_tally::spaces_told;
use crate::heard_step::{heard_ok, lemma_told_idle, slot_told};
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::seen_at;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::resting::lemma_tps_back;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::evict::{path_slot, slots};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_ran::ack_tp_in;
use quictls::api_spec::qs_tls::{answers, tls_fold};
use quictls::qsg::unheard::{lemma_undisturbed_count, undisturbed};

verus! {

// =====================================================================================================================
// What the views tell
// =====================================================================================================================

/// Recovery's round trip of each path is the acts' of its address: `paths_run::rtt_told` of the walk.
pub open spec fn rtt_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) ==> s.v.rtt.contains_key(path_slot(q)) && s.v.cc.contains_key(path_slot(q))
        && s.v.rtt[path_slot(q)] == rtt(h, cfg, l, a, m[q])
}

/// Slot `c` is one life's and open at view `k`.
pub open spec fn open_one(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    led_of(run, units, k).0.who.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
}

#[verifier::opaque]
pub open spec fn rtts_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    rtt_as(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// At every view.
#[verifier::opaque]
pub open spec fn rtts_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] open_one(run, units, k, c) ==> rtts_at(h, cfg, ls, run, units, k, c)
}

/// A unit that ends a connection begins and ends with the acts on a path that the slot knew before it.
pub open spec fn road_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId) -> bool {
    let j = led_of(run, units, m).0.who[c];
    let at = run[m].slots[c].addrs;
    &&& at.contains_value(current_path(h, cfg, ls[j], whole_of(run, units, m)[j]))
    &&& at.contains_value(current_path(h, cfg, ls[j], whole_of(run, units, m + 1)[j]))
}

#[verifier::opaque]
pub open spec fn ends_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|m: int, c: ConnId| 0 <= m < units.len() && #[trigger] open_one(run, units, m, c) && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
        ==> road_at(h, cfg, ls, run, units, m, c)
}

/// No clock read found a close of life `j` held back by the amplification limit.
#[verifier::opaque]
pub open spec fn never_held(run: Seq<SpecServer>, units: Seq<Unit>, j: int) -> bool {
    forall|r: int, c: ConnId| 0 <= r < units.len() && led_of(run, units, r).0.who.contains_key(c) && led_of(run, units, r).0.who[c] == j
        ==> !#[trigger] holds_back(run[r], units[r], c)
}

// =====================================================================================================================
// The slot at a view
// =====================================================================================================================

proof fn lemma_slot_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
    ensures
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        quic::api::conn::conn_inv(run[m].slots[c].q.h3s.conn),
        crate::slot_paths::slot_on_paths(run[m].slots[c]),
        hs_at(run[m].slots[c]),
        crate::dropped::slot_sound(run[m].slots[c].q),
{
    hide(server_ok_run);
    reveal(run_told);
    crate::birthplace::lemma_unit_sound(h, cfg, run, units, m);
    assert(crate::dropped::slot_sound(run[m].slots[c].q)) by {
        reveal(crate::dropped::slots_sound);
    }
    lemma_view_slot(h, cfg, run, units, m, c);
    assert(quic::api::conn::conn_inv(run[m].slots[c].q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
    }
}

/// The life's transport parameters at a view are the ones it has in the end.
proof fn lemma_tp_at(w: World, s: SpecServer, ts: Seq<Life>, ls: Seq<Life>, c: ConnId)
    requires
        world_ok(s, w),
        tps_as(w, ts),
        tps_as(w, ls),
        w.who.contains_key(c),
        0 <= w.who[c] < ls.len(),
    ensures
        0 <= w.who[c] < w.ls.len() && ts[w.who[c]].tp == ls[w.who[c]].tp && w.ls[w.who[c]].tp == ls[w.who[c]].tp,
{
    reveal(world_ok);
    reveal(tps_as);
    assert(w.who.dom().contains(c));
}

#[verifier::opaque]
spec fn spaces_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun) -> bool {
    spaces_told(h, cfg, l, a, r)
}

/// The spaces at a view are as the acts have them: of `lemma_viewed_told`, this alone.
proof fn lemma_spaces_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        tps_as(led_of(run, units, m).0, ls),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        spaces_as(h, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    crate::home_fired::lemma_viewed_told(h, cfg, ls, run, units, m, c);
    reveal(spaces_as);
}

/// TLS by the acts of an open slot of one life, wherever its client was: the handshake's phase, and the client's max_ack_delay.
#[verifier::spinoff_prover]
proof fn lemma_view_tls_any(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        s.cfg == cfg,
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        spaces_as(h, cfg, l, fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
    ensures
        ({
            let (q, a) = (s.slots[c].q, fs[w.who[c]]);
            &&& tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, q.log)
            &&& q.tls.cfg == cfg.chains && q.tls.tp == l.tp
            &&& hs_complete(h, cfg, l, a) == (q.tls.hs.phase is Complete)
            &&& their_mad(tls(h, cfg, l, a).1) == ack_tp_in(q.log).mad
        }),
{
    hide(tls::server::spec_on_crypto);
    let (q, j) = (s.slots[c].q, w.who[c]);
    reveal(spaces_as);
    crate::home_tally::lemma_app_told(h, cfg, l, s, w, fs, c);
    lemma_slot_log_any(h, cfg, l, s, w, fs, c);
    crate::home_log::lemma_tp_same(q.log);
    assert(tls_fold(cfg.chains, l.tp, q.log).1 == answers(q.log)) by {
        assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
            reveal(heard_ok);
        }
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
}

/// The same from the run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
        led_of(run, units, m).0.who[c] == j,
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
    ensures
        ({
            let (q, a) = (run[m].slots[c].q, whole_of(run, units, m)[j]);
            &&& tls(h, cfg, ls[j], a) == tls_fold(cfg.chains, ls[j].tp, q.log)
            &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
            &&& hs_complete(h, cfg, ls[j], a) == (q.tls.hs.phase is Complete)
            &&& their_mad(tls(h, cfg, ls[j], a).1) == ack_tp_in(q.log).mad
        }),
{
    hide(server_ok_run);
    lemma_read_seen(h, cfg, run, units, m);
    lemma_spaces_at(h, cfg, ls, run, units, m, c);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, m);
    let (s, w) = (run[m], led_of(run, units, m).0);
    lemma_tp_at(w, s, ts, ls, c);
    lemma_view_tls_any(h, cfg, ls[j], s, w, whole_of(run, units, m), c);
}

/// The backoff of an open slot of one life is within the shift (RFC 9002 §6.2.1).
proof fn lemma_slot_backoff(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        tps_as(led_of(run, units, m).0, ls),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[m].slots[c].q.h3s.conn.ld.now_state().v.pto_count <= quic::api::recovery::MAX_PTO_SHIFT,
{
    hide(server_ok_run);
    crate::home_tally::lemma_home_tally(h, cfg, ls, run, units, m, c);
    lemma_viewed_count(h, cfg, ls, run, units, m, c);
}

/// What TLS says by the whole acts of a life is what its slot's log says, wherever the client was (`home_unit::lemma_before_unit`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_log_any(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        l.tp == w.ls[w.who[c]].tp,
    ensures
        tls(h, cfg, l, fs[w.who[c]]) == tls_fold(cfg.chains, l.tp, s.slots[c].q.log),
        s.slots[c].q.tls.cfg == cfg.chains && s.slots[c].q.tls.tp == l.tp,
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts)) by {
        assert(ticks_ok(s.hist, m));
    }
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
}

/// The client's limits and the handshake's phase, where TLS by the acts `a` is what the log says.
#[verifier::spinoff_prover]
proof fn lemma_log_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, sh: Seq<Ev>, m: Life)
    requires
        crate::dropped::slot_sound(q),
        slot_told(sh, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, q.log),
        q.tls.cfg == cfg.chains && q.tls.tp == l.tp,
        exists|od: Seq<u8>, at: int| #[trigger] crate::tp_ids::ids_told(h, cfg, l.tp, od, at),
    ensures
        q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1),
        tps_seen(h, cfg, l, a, q),
        hs_complete(h, cfg, l, a) == (q.tls.hs.phase is Complete),
{
    hide(tls::server::spec_on_crypto);
    let t = tls(h, cfg, l, a);
    assert(tls_fold(cfg.chains, l.tp, q.log).0 == q.tls.hs && tls_fold(cfg.chains, l.tp, q.log).1 == answers(q.log)
        && quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    assert(hs_complete(h, cfg, l, a) == (t.0.phase is Complete)) by {
        reveal(hs_complete);
    }
    lemma_sound_told(q);
    lemma_theirs(q);
    reveal(tps_seen);
    lemma_tps(h, cfg, q, sh, cfg, m);
}

/// The same of an open slot of one life whose timer is due, wherever its client was.
#[verifier::spinoff_prover]
proof fn lemma_slot_theirs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
        open_one(run, units, m, c),
        led_of(run, units, m).0.who[c] == j,
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
    ensures
        ({
            let (q, a) = (run[m].slots[c].q, whole_of(run, units, m)[j]);
            &&& q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, ls[j], a).1)
            &&& tps_seen(h, cfg, ls[j], a, q)
            &&& hs_complete(h, cfg, ls[j], a) == (q.tls.hs.phase is Complete)
        }),
{
    hide(server_ok_run);
    lemma_slot_at(h, cfg, run, units, ts, m, c);
    lemma_slot_tls(h, cfg, run, units, ts, ls, m, c, j);
    lemma_read_seen(h, cfg, run, units, m);
    let (s, w, fs) = (run[m], led_of(run, units, m).0, whole_of(run, units, m));
    let (q, l) = (s.slots[c].q, ls[j]);
    lemma_tp_at(w, s, ts, ls, c);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, m);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    crate::reasons::lemma_began(h, cfg, ts, j);
    lemma_log_theirs(h, cfg, l, fs[j], q, s.hist, w.ls[j]);
}

/// A slot keeps the paths it has an address for.
proof fn lemma_addr_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, p: PathId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].addrs.contains_key(p),
    ensures
        new.slots[c].addrs.contains_key(p),
{
    if u is Datagram && new.slots[c].addrs != old.slots[c].addrs {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        assert(dispatch_ok(old, d, from, now, rnd, new));
        assert(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    }
}

// =====================================================================================================================
// The probe timeout that the ending unit left
// =====================================================================================================================

/// No less than any path's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pto_has(n: SpecSlot, p: PathId)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(p),
    ensures
        ({
            let b = n.q.h3s.conn;
            b.v_pto_spec() >= rtt_base(b.ld.now_state().v.rtt[path_slot(p)], b.v_peer_mad_spec(), PacketKind::OneRtt)
        }),
{
    let b = n.q.h3s.conn;
    let (w, mad) = (b.ld.now_state().v, b.v_peer_mad_spec());
    reveal(quic::conn::conn_ld_ok);
    lemma_unfold_v_pto_spec(b);
    let ps = b.paths.paths;
    quic::api_spec::conn_paths::lemma_conn_paths(b);
    assert(ps.has(p)) by {
        assert(n.addrs.dom().contains(p));
    }
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == p;
    let ids = slots(ps.ids());
    assert(ids[i] == path_slot(p));
    quic::conn::lemma_pto_max_ge(w, ids, mad, i);
}

/// An act that is no packet taken, no TLS call, no forgetting and no clock read: what a datagram sent, HTTP/3's reads and answers, a
/// packet refused and a transmit's polls leave.
pub open spec fn quiet_act(y: Act) -> bool {
    !(y is Opened) && !(y is Tls) && !(y is Dropped) && !(y is Tick)
}

pub open spec fn quiet() -> spec_fn(Act) -> bool {
    |y: Act| quiet_act(y)
}

/// What such acts after `f` leave: TLS, the time, and each round trip.
#[verifier::spinoff_prover]
proof fn lemma_quiet_leaves(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        f.len() > 0,
        goes_on(f, g, quiet()),
    ensures
        tls(h, cfg, l, g) == tls(h, cfg, l, f),
        time_of(h, g) == time_of(h, f),
        rtt(h, cfg, l, g, x).smoothed == rtt(h, cfg, l, f, x).smoothed,
        rtt(h, cfg, l, g, x).var == rtt(h, cfg, l, f, x).var,
    decreases g.len(),
{
    reveal(goes_on);
    if g.len() == f.len() {
        assert(g =~= f);
    } else {
        let e = g.drop_last();
        assert(goes_on(f, e, quiet())) by {
            assert(e.take(f.len() as int) =~= g.take(f.len() as int));
            assert forall|i: int| f.len() <= i < e.len() implies (quiet())(#[trigger] e[i]) by {
                assert(e[i] == g[i]);
            }
        }
        lemma_quiet_leaves(h, cfg, l, f, e, x);
        let y = g[g.len() - 1];
        assert((quiet())(g[g.len() - 1]));
        assert(e.push(y) =~= g);
        assert(e.push(y).drop_last() =~= e);
        assert(e.push(y).last() == y);
        lemma_still_tls(h, cfg, l, e, y);
        lemma_still_rtt(h, cfg, l, e, y, x);
    }
}

/// The acts put after `f` go on from it by quiet ones.
proof fn lemma_put_quiet(f: Seq<Act>, xs: Seq<Act>)
    requires
        forall|v: int| 0 <= v < xs.len() ==> slight(#[trigger] xs[v]),
    ensures
        goes_on(f, put_all(f, xs), quiet()),
    decreases xs.len(),
{
    reveal(goes_on);
    if xs.len() == 0 {
        assert(put_all(f, xs) =~= f);
        assert(f.take(f.len() as int) =~= f);
    } else {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies slight(#[trigger] ys[v]) by {
            assert(ys[v] == xs[v]);
        }
        lemma_put_quiet(f, ys);
        let y = xs[xs.len() - 1];
        assert(slight(y) && !is_rec(y));
        let g = put_all(f, ys);
        let z = moved(g, y);
        assert(quiet_act(z));
        assert(put_all(f, xs) == g.push(z));
        assert(g.push(z).take(f.len() as int) =~= g.take(f.len() as int));
        assert forall|i: int| f.len() <= i < g.push(z).len() implies (quiet())(#[trigger] g.push(z)[i]) by {
            if i < g.len() {
                assert(g.push(z)[i] == g[i]);
            }
        }
    }
}

/// The ending unit's acts, a transmit's polls woven among them or not, go on by quiet ones.
#[verifier::spinoff_prover]
proof fn lemma_ender_goes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() > 0,
        ({
            let xs = led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int);
            forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t])
        }),
    ensures
        goes_on(whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], quiet()),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    if ends_here(old, u, new, w1, j) {
        let d = leader(w1, j);
        lemma_unit_at(h, cfg, run, units, m);
        assert(j < w1.ls.len()) by {
            reveal(crate::judged_run::unit_at);
        }
        lemma_ends_shape(h, old, u, new, w, w1, whole_of(run, units, m), j);
        let o = old.slots[d].q.h3s.conn.ld.steps.len() as int;
        assert(puts_all(xs, quiet())) by {
            reveal(puts_all);
            assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies (quiet())(#[trigger] moved(a, xs[i])) by {
                assert(slight(xs[i]));
            }
        }
        assert forall|y: Act| #[trigger] poll_added(y) implies (quiet())(y) by {}
        lemma_polls_woven(end_ld(old, u->Transmit_now, new, d), new.slots[d].addrs, o, f, xs, quiet());
    } else if cuts_here(old, u, new, w1, j) {
        // no packet was taken: recovery did nothing that shows
        let e = old.slots[c].q.h3s.conn.ld;
        let z = cut_ld(old, u->Datagram_now, new, c);
        assert forall|t: int| w.ls[j].acts.len() <= t < w1.ls[j].acts.len() implies !((#[trigger] w1.ls[j].acts[t]) is Opened) by {
            assert(w1.ls[j].acts[t] == xs[t - w.ls[j].acts.len()]);
            assert(slight(xs[t - w.ls[j].acts.len()]));
        }
        lemma_unit_at(h, cfg, run, units, m);
        assert(j < w1.ls.len()) by {
            reveal(crate::judged_run::unit_at);
        }
        lemma_went_on(h, cfg, run, units, m);
        lemma_went_worlds(h, old, u, new, w, w1);
        assert(led(w1, j) && leader(w1, j) == c);
        lemma_cuts_shape(h, old, u, new, w, w1, whole_of(run, units, m), j);
        crate::gone_kept::lemma_no_got(h, cfg, run, units, m, c, j);
        lemma_cut_lead(old, u->Datagram_now, new, c);
        assert forall|v: int| e.steps.len() <= v < z.steps.len() implies still((#[trigger] z.steps[v]).act) by {
            reveal(all_still);
        }
        lemma_woven_silent(z, new.slots[c].addrs, e.steps.len() as int, f, xs, xs.len() as int);
        lemma_put_quiet(f, xs);
    } else {
        lemma_put_quiet(f, xs);
    }
}

/// Three times the probe timeout that slot `n` has, after a quiet end from `o`, is what the acts `f` and the slight ones `xs` after them
/// say a connection is kept: they are on a path of `o`'s.
#[verifier::spinoff_prover]
proof fn lemma_deaf_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, o: SpecSlot, n: SpecSlot, p: PathId)
    requires
        f.len() > 0,
        goes_on(f, g, quiet()),
        quic::conn::conn_ld_ok(o.q.h3s.conn) && quic::conn::conn_ld_ok(n.q.h3s.conn),
        undisturbed(o.q.h3s.conn, n.q.h3s.conn),
        o.q.h3s.conn.ld.now_state().v.pto_count <= quic::api::recovery::MAX_PTO_SHIFT,
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(p),
        o.q.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(p)),
        o.q.h3s.conn.ld.now_state().v.cc.contains_key(path_slot(p)),
        o.q.h3s.conn.ld.now_state().v.rtt[path_slot(p)] == rtt(h, cfg, l, f, current_path(h, cfg, l, g)),
        o.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, f).1),
    ensures
        n.q.h3s.conn.v_pto_spec() == u64::MAX || 3 * n.q.h3s.conn.v_pto_spec() >= kept_for(h, cfg, l, g, false),
        time_of(h, g) == time_of(h, f),
{
    let (a, b) = (o.q.h3s.conn, n.q.h3s.conn);
    let f1 = g;
    let cur = current_path(h, cfg, l, f1);
    let z = path_slot(p);
    let (va, vb) = (a.ld.now_state().v, b.ld.now_state().v);
    lemma_quiet_leaves(h, cfg, l, f, f1, cur);
    lemma_undisturbed_count(a, b);
    assert(quic::api_spec::ld_rtt::rtt_like(va, vb, z)) by {
        reveal(quic::conn::conn_ld_ok);
        reveal(quic::api_spec::ld_run::LdRun::grew);
        assert(b.ld.at(a.ld.steps.len() as int) == a.ld.now_state());
        quic::api_spec::ld_rtt::lemma_rtt_like(b.ld, a.ld.steps.len() as int, b.ld.steps.len() as int, z);
    }
    assert(b.v_peer_mad_spec() == a.v_peer_mad_spec()) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(b);
    }
    lemma_pto_has(n, p);
    let mad = b.v_peer_mad_spec();
    assert(mad == their_mad(tls(h, cfg, l, f1).1));
    assert(rtt_base(vb.rtt[z], mad, PacketKind::OneRtt) == rtt_base(rtt(h, cfg, l, f1, cur), mad, PacketKind::OneRtt));
    lemma_three(h, cfg, l, f1, cur);
}

/// The path the acts are on, before the ending unit (`after` false) or after it, is one of the slot's, and the slot has its round trip
/// by the acts before.
proof fn lemma_road_rtt(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, after: bool) -> (p: PathId)
    requires
        0 <= m < units.len(),
        open_one(run, units, m, c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (o, f) = (run[m].slots[c], whole_of(run, units, m)[j]);
            let cur = current_path(h, cfg, ls[j], whole_of(run, units, if after { m + 1 } else { m })[j]);
            let v = o.q.h3s.conn.ld.now_state().v;
            &&& o.addrs.contains_key(p) && o.addrs[p] == cur
            &&& v.rtt.contains_key(path_slot(p)) && v.cc.contains_key(path_slot(p))
            &&& v.rtt[path_slot(p)] == rtt(h, cfg, ls[j], f, cur)
        }),
{
    let j = led_of(run, units, m).0.who[c];
    let o = run[m].slots[c];
    let cur = current_path(h, cfg, ls[j], whole_of(run, units, if after { m + 1 } else { m })[j]);
    assert(o.addrs.contains_value(cur)) by {
        reveal(ends_road);
        assert(road_at(h, cfg, ls, run, units, m, c));
    }
    let p = choose|p: PathId| o.addrs.contains_key(p) && o.addrs[p] == cur;
    assert(rtts_at(h, cfg, ls, run, units, m, c)) by {
        reveal(rtts_told);
    }
    reveal(rtts_at);
    p
}

/// The acts of a life at a view tell the view's time.
pub(crate) proof fn lemma_view_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        led_of(run, units, m).0.ls[j].acts.len() > 0,
        whole_of(run, units, m)[j].len() > 0,
        time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let f = whole_of(run, units, m)[j];
    assert(w.ls[j].acts.len() > 0 && time_of(h, w.ls[j].acts) == run[m].last_now) by {
        lemma_idled(h, cfg, run, units, m);
        reveal(idled_at);
    }
    lemma_led_heard(h, cfg, run, units, m);
    lemma_read_seen(h, cfg, run, units, m);
    assert(strip(f) == strip(w.ls[j].acts) && starts(f) && starts(w.ls[j].acts)) by {
        reveal(wholes);
        reveal(world_ok);
        assert(ticks_ok(run[m].hist, w.ls[j]));
    }
    lemma_strip_len(w.ls[j].acts);
    lemma_strip_len(f);
    lemma_blind(h, f);
    lemma_blind(h, w.ls[j].acts);
}

/// Three times the probe timeout that the unit `m` left is what the acts say the connection is kept, from the time of that unit.
#[verifier::spinoff_prover]
proof fn lemma_paths_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
    ensures
        ({
            let (f, p) = (whole_of(run, units, m + 1)[j], run[m + 1].slots[c].q.h3s.conn.v_pto_spec());
            &&& p == u64::MAX || end_of(run, m, c) >= time_of(h, f) + kept_for(h, cfg, ls[j], f, false)
            &&& time_of(h, f) == run[m].last_now
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_ender(h, cfg, run, units, m, i, c, v);
    let (o, n) = (run[m].slots[c], run[m + 1].slots[c]);
    let (a, b) = (o.q.h3s.conn, n.q.h3s.conn);
    let timed = times_out(run[m], units[m], run[m + 1], c);
    assert(a.v_phase_spec() is Open && !(b.v_phase_spec() is Open) && undisturbed(a, b) && quic::conn::conn_ld_ok(a)
        && quic::conn::conn_ld_ok(b)) by {
        reveal(unit_ended);
    }
    assert(open_one(run, units, m, c));
    let f = whole_of(run, units, m)[j];
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    lemma_view_time(h, cfg, run, units, m, c, j);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let p = lemma_road_rtt(h, cfg, ls, run, units, m, c, true);
    lemma_slot_tls(h, cfg, run, units, ts, ls, m, c, j);
    assert(a.v_peer_mad_spec() == ack_tp_in(o.q.log).mad) by {
        reveal(unit_ended);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    assert(crate::slot_paths::slot_on_paths(n)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(n.addrs.contains_key(p)) by {
        assert(unit_ok(run[m], units[m], run[m + 1]));
        lemma_addr_kept(run[m], units[m], run[m + 1], c, p);
    }
    lemma_slot_backoff(h, cfg, run, units, ls, m, c);
    lemma_ender_goes(h, cfg, run, units, m, c, j);
    lemma_deaf_pto(h, cfg, ls[j], f, whole_of(run, units, m + 1)[j], o, n, p);
}

/// No clock read from view `m` to view `i` found the close of the life's slot held back.
pub(crate) proof fn lemma_unheld(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= i < units.len(),
        stays(run, c, m, i),
        led_of(run, units, i).0.who[c] == j,
        never_held(run, units, j),
    ensures
        !held_in(run, units, m, i, c),
{
    hide(server_ok_run);
    assert forall|r: int| m <= r < i implies !#[trigger] holds_back(run[r], units[r], c) by {
        assert(stays(run, c, r, i));
        lemma_who_back(h, cfg, run, units, r, i, c);
        reveal(never_held);
    }
}

/// It was kept for three times its PTO.
#[verifier::spinoff_prover]
proof fn lemma_paths_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(b.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        end_of(run, m, c) <= run[i].last_now,
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() != u64::MAX,
    ensures
        exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], g.drop_last(), n),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let e = g.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_paths_late(h, cfg, run, units, ts, ls, m, i, c, v, j);
    if moved_about(h, ts[j]) {
        lemma_unheld(h, cfg, run, units, m + 1, i, c, j);
    }
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    lemma_ender_now(h, cfg, run, units, m, i, c, v);
    lemma_lasted(h, cfg, ls[j], e, f, run[i].last_now);
}

// =====================================================================================================================
// A timer that ran out
// =====================================================================================================================

/// `gone_moved::lemma_moved_waited` of a path that the slot knows, active or not: the timeout is the longest.
#[verifier::spinoff_prover]
proof fn lemma_paths_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, p: PathId, now: u64)
    requires
        quic::api::conn::conn_inv(s.q.h3s.conn),
        s.q.h3s.conn.v_phase_spec() is Open,
        crate::slot_paths::slot_on_paths(s),
        s.addrs.contains_key(p) && s.addrs[p] == current_path(h, cfg, l, a),
        s.q.h3s.conn.ld.now_state().v.rtt[path_slot(p)] == rtt(h, cfg, l, a, s.addrs[p]),
        s.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, a).1),
        times_seen(h, a, s),
        tps_seen(h, cfg, l, a, s.q),
        hs_at(s),
        crate::dropped::slot_sound(s.q),
        time_of(h, a) == now,
        hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete),
        s.q.h3s.conn.v_deadline_passed(now),
        now < u64::MAX,
    ensures
        waited_at(h, cfg, l, a, a.len() as int),
{
    reveal(tps_seen);
    reveal(times_seen);
    let k = s.q.h3s.conn;
    assert(quic::conn::conn_ld_ok(k));
    lemma_deadline_open(k, now);
    lemma_unfold_v_hs_dl_spec(k);
    assert(k.live.complete == (s.q.tls.hs.phase is Complete)) by {
        lemma_sound_told(s.q);
        lemma_unfold_v_live(k, PacketKind::OneRtt);
    }
    lemma_pto_has(s, p);
    let (u, y) = (cfg.params@.max_idle_timeout, their_tp(tls(h, cfg, l, a).1).max_idle_timeout);
    let t = if u == 0 { y } else if y == 0 || u < y { u } else { y };
    if t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec() {
        lemma_idle_from(h, cfg, l, a, current_path(h, cfg, l, a), k.v_pto_spec(), t, now);
    }
    lemma_waited_here(h, cfg, l, a, now);
}

/// The timer unit `m` found the deadline of the life's acts passed.
#[verifier::spinoff_prover]
proof fn lemma_timer_due(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        units[m] is Timer,
        timed_slot(run, units, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m].slots[c].q.h3s.conn.v_deadline_passed(run[m].last_now),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len() && j < led_of(run, units, m).0.ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
    ensures
        waited_at(h, cfg, ls[j], whole_of(run, units, m)[j], whole_of(run, units, m)[j].len() as int),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let f = whole_of(run, units, m)[j];
    let (s, now) = (run[m].slots[c], run[m].last_now);
    assert(open_one(run, units, m, c));
    assert(!(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
        assert(times_out(run[m], units[m], run[m + 1], c));
    }
    let p = lemma_road_rtt(h, cfg, ls, run, units, m, c, false);
    lemma_slot_at(h, cfg, run, units, ts, m, c);
    lemma_read_times(h, cfg, run, units, m, c);
    lemma_view_time(h, cfg, run, units, m, c, j);
    lemma_slot_theirs(h, cfg, run, units, ts, ls, m, c, j);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
    lemma_paths_due(h, cfg, ls[j], f, s, p, now);
}

/// A timer had run out at unit `m`: `g` are the acts of the life (`gone_waited::lemma_timed_waited`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_paths_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int,
    b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
    ensures
        exists|n: int| #[trigger] waited_at(h, cfg, ls[j], g.drop_last(), n),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    lemma_timer_now(h, cfg, run, units, ts, m, i, c);
    lemma_timer_acts(h, cfg, run, units, m, i, c, b, g);
    let f = whole_of(run, units, m)[j];
    lemma_tps_back(h, cfg, run, units, ts, m, n);
    lemma_tps_back(h, cfg, run, units, ls, m, n);
    lemma_timer_due(h, cfg, run, units, ts, ls, m, i, c, j);
    lemma_waited_on(h, cfg, ls[j], f, g.drop_last());
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// `lemma_paths_else` of a connection that the unit ending it found past (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_ended_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        same_life(ts[j], ls[j]),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(l.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    let a = l.drop_last();
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_tps_back(h, cfg, run, units, ts, m, n);
    lemma_tps_back(h, cfg, run, units, ls, m, n);
    // an unbounded timeout is never past
    assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() != u64::MAX) by {
        crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    }
    lemma_paths_lasts(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
}

/// ... of one that its timer dropped.
#[verifier::spinoff_prover]
proof fn lemma_ended_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        same_life(ts[j], ls[j]),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(l.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        exists|k: int| #[trigger] timed_slot(run, units, k, i, c),
    ensures
        kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    let a = l.drop_last();
    let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
    lemma_paths_timed(h, cfg, run, units, ts, ls, k, i, c, j, l, g);
}

/// What its client asked for (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_asked_for(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(l.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        !(spent(h, cfg, ts[j], l.drop_last()) && numbers_out(h, l.drop_last())),
        !(end_of(run, m, c) <= run[i].last_now),
        !exists|k: int| #[trigger] timed_slot(run, units, k, i, c),
    ensures
        asked_ever(h, l.drop_last()),
{
    hide(spent);
    lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, l.drop_last());
}

/// ... of any other: its client asked for too much.
#[verifier::spinoff_prover]
proof fn lemma_ended_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        same_life(ts[j], ls[j]),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(l.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        !(spent(h, cfg, ts[j], l.drop_last()) && numbers_out(h, l.drop_last())),
        !(end_of(run, m, c) <= run[i].last_now),
        !exists|k: int| #[trigger] timed_slot(run, units, k, i, c),
    ensures
        kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    let a = l.drop_last();
    lemma_asked_for(h, cfg, run, units, ts, m, i, c, v, j, l);
    lemma_why_blind(h, a, g.drop_last(), run[i].hist.len() as int);
}


#[verifier::spinoff_prover]
pub(crate) proof fn lemma_paths_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        same_life(ts[j], ls[j]),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(l.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
    ensures
        kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    hide(spent);
    let a = l.drop_last();
    if spent(h, cfg, ts[j], a) && numbers_out(h, a) {
        // its numbers are used up: the clause's own ground
        lemma_why_blind(h, a, g.drop_last(), run[i].hist.len() as int);
        reveal(crate::strip::same_life);
        crate::gone_pn::lemma_rest_is_spent(h, cfg, ts[j], ls[j], a, g.drop_last());
    } else if end_of(run, m, c) <= run[i].last_now {
        lemma_ended_lasts(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        lemma_ended_timed(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
    } else {
        lemma_ended_asked(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
    }
}

/// `master::gone_kept` of a life whatever addresses its client used: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
    ensures
        gone_kept(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    let g = z.acts.drop_last();
    if z.acts.len() > 0 && z.acts.last() is Gone && exists|s: int| #[trigger] spoke_last(g, s) {
        let s = choose|s: int| #[trigger] spoke_last(g, s);
        assert(server_ok_run(h, cfg, run, units)) by {
            reveal(run_told);
        }
        lemma_rest_last(l, z);
        let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
        assert(l.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
        assert(strip(z.acts) == strip(l.acts)) by {
            reveal(same_life);
        }
        let v = lemma_spoke_blind(l.acts.drop_last(), g, s);
        let m = lemma_ends_unit(h, cfg, run, units, i, c);
        if !run[m].slots.contains_key(c) {
            lemma_born_mute(h, cfg, run, units, m, i, c, v);
        }
        lemma_paths_else(h, cfg, run, units, ts, ls, m, i, c, v, j, l.acts, z.acts);
    }
}

// =====================================================================================================================
// The first path
// =====================================================================================================================

/// Until the handshake is complete, and on a server confirmed (RFC 9001 §4.1.2), the path a server is on is the one its first datagram
/// made, wherever the client's later ones came from (RFC 9000 §9): so of a connection whose close a clock read finds held back, it is
/// the address of the life's first datagram that may not be sent more.
#[verifier::spinoff_prover]
pub proof fn lemma_first_active(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Observe && units[k]->e is Clock,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !run[k].slots[c].q.h3s.conn.live.complete,
    ensures
        ({
            let s = run[k].slots[c];
            let w = led_of(run, units, k).0;
            &&& s.q.h3s.conn.paths.paths.active_spec() == 0
            &&& s.addrs.contains_key(0) && s.addrs.dom() =~= set![0 as PathId]
            &&& s.addrs[0] == ev_peer(h[born(w.ls[w.who[c]])])
        }),
{
    hide(server_ok_run);
    let s = run[k].slots[c];
    let v = s.q.h3s.conn;
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
        reveal(crate::dropped::slot_sound);
    }
    crate::birthplace::lemma_homes(h, cfg, run, units, k);
    assert(s.addrs.contains_key(0) && s.addrs[0] == ev_peer(h[born(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]])])) by {
        reveal(crate::birthplace::homes);
    }
    assert(crate::slot_paths::slot_on_paths(s)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(quic::api_spec::held::one_path(v)) by {
        reveal(quic::api::conn::conn_inv);
    }
    reveal(quic::api_spec::held::one_path);
    quic::api_spec::conn_paths::lemma_conn_paths(v);
    let ps = v.paths.paths;
    ps.lemma_wf();
    assert(s.addrs.dom().contains(0));
    assert(ps.has(0));
    assert(ps.has(ps.active_spec()));
    assert forall|p: PathId| #[trigger] s.addrs.dom().contains(p) implies p == 0 by {
        assert(ps.has(p));
    }
    assert(s.addrs.dom() =~= set![0 as PathId]);
}

/// A close held back once the handshake is complete: what the path may be sent is less than `CLOSE_BARE_MAX`, the close having no
/// reason (`aead_worn::worn_told`).
pub proof fn lemma_held_bare(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        holds_back(run[m], units[m], c),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.live.complete,
    ensures
        ({
            let q = run[m].slots[c].q.h3s.conn;
            q.v_budget_at(q.paths.paths.active_spec()) < quic::conn::CLOSE_BARE_MAX
        }),
{
    hide(server_ok_run);
    crate::gens::lemma_slots_upto(h, cfg, run, units, m);
    let w = led_of(run, units, m).0;
    let q = run[m].slots[c].q;
    assert(crate::aead_worn::worn_told(run[m].hist, w.owner, w.who[c], w.ls[w.who[c]].acts, q)) by {
        reveal(crate::gens::slots_led);
    }
    assert(q.h3s.conn.v_close_spec() matches Some(x) && x.2.len() == 0) by {
        reveal(crate::aead_worn::worn_told);
        reveal(quictls::why_known::why_so);
    }
}

} // verus!
