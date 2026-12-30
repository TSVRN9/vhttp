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

// =====================================================================================================================
// The probe timeout that the ending unit left
// =====================================================================================================================

/// An act that is no packet taken, no TLS call, no forgetting and no clock read: what a datagram sent, HTTP/3's reads and answers, a
/// packet refused and a transmit's polls leave.
pub open spec fn quiet_act(y: Act) -> bool {
    !(y is Opened) && !(y is Tls) && !(y is Dropped) && !(y is Tick)
}

pub open spec fn quiet() -> spec_fn(Act) -> bool {
    |y: Act| quiet_act(y)
}

// =====================================================================================================================
// A timer that ran out
// =====================================================================================================================

// =====================================================================================================================
// The clause
// =====================================================================================================================

// =====================================================================================================================
// The first path
// =====================================================================================================================

} // verus!
