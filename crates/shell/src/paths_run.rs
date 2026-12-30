//! What recovery keeps of each path of every open slot at every view (row mm-rec-paths, docs/areas/cl-recpaths.md). The bytes in flight
//! hold of every view (`paths_rtt::lemma_paths_flights`); the round trips and the windows are of `paths_all::lemma_paths_carried`, under
//! its premises (`lemma_paths_views`). Here too: what a unit that hears no datagram keeps of the round trips (`lemma_quiet_view`), and
//! that a connection's first unit sends nothing in flight (`lemma_kept_born`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::fits_run::{lemma_open_any, lemma_tps_back};
use crate::home::{lemma_mute_add, lemma_mute_push};
use crate::home_ack::{lemma_pkt_flown, lemma_run_split};
#[cfg(verus_keep_ghost)]
use crate::home_lasting::all_lasting;
#[cfg(verus_keep_ghost)]
use crate::home_run::hushed;
use crate::home_rtt::tps_as;
#[cfg(verus_keep_ghost)]
use crate::h3_told::is_said;
use crate::heard_step::act_of;
use crate::home_unit::{acts_as, hears, lemma_calm_hushed, lemma_more_heard, lemma_more_quiet, lemma_pumped_is, lemma_unit_quiet, quiet_on};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_all::{dg_held, lemma_carried_rtt, lemma_paths_carried, open_carried};
use crate::paths_calm::*;
use crate::paths_carry::carried;
use crate::paths_fits::windows_told;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
use crate::paths_win::win_all;
use crate::paths_fits_run::{told_view, told_views};
use crate::paths_home::path_unmet;
use crate::paths_load::lemma_paths_load;
use crate::paths_rtt::{lemma_paths_flights, lemma_unmet_rtt, none_to};
#[cfg(verus_keep_ghost)]
use crate::pathed::{lemma_pathed_still, on_road, road};
use crate::recs::{flights, recorded, recs_told, tied};
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slots_on_paths};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_batches::{lemma_batch_sent, lemma_unsent_rtt};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_idle, lemma_idle_cat, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{calm, lemma_calm_pumped, lemma_calm_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{heard, log_by, stashed};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{entry_ran, log_ran};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::pump_step;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::qsg::rans::lemma_ran_pump;
use quictls::glue::TlsCall;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// What a unit keeps
// =====================================================================================================================

/// Recovery keeps each path of the table `m`, and its round trip is the one the acts `a` give its address (RFC 9002 §5).
#[verifier::opaque]
pub open spec fn rtt_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) ==> s.v.rtt.contains_key(path_slot(q)) && s.v.cc.contains_key(path_slot(q))
        && s.v.rtt[path_slot(q)] == rtt(h, cfg, l, a, m[q])
}

pub open spec fn open_led(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    led_of(run, units, k).0.who.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
}

#[verifier::opaque]
pub open spec fn rtt_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    rtt_told(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// Recovery keeps each path of the table, and it has in flight what the acts have to its address; an address with no path is unmet
/// (RFC 9002 B.2).
#[verifier::opaque]
pub open spec fn flight_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let (a, v, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state().v, run[k].slots[c].addrs);
    &&& addrs_apart(m)
    &&& forall|q: PathId| #[trigger] m.contains_key(q) ==> v.cc.contains_key(path_slot(q))
        && flight_bytes(h, cfg, ls[j], a, m[q]) == v.cc[path_slot(q)].bytes_in_flight
    &&& forall|to: Addr| !m.contains_value(to) ==> #[trigger] path_unmet(h, cfg, ls[j], a, to)
}

/// Unit `i` leaves the round trips of slot `c` told.
pub open spec fn rtt_kept_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    open_led(run, units, i + 1, c) && (led_of(run, units, i).0.who.contains_key(c) ==> rtt_view(h, cfg, ls, run, units, i, c)) ==> rtt_view(
        h, cfg, ls, run, units, i + 1, c)
}

/// A pump of a slot that keeps no datagram: it takes none up (RFC 9001 §5.7).
pub open spec fn idle_pump(old: SpecServer, u: Unit, c: ConnId) -> bool {
    u is Pump && old.slots[c].q.stash is None
}

/// No window of a life lasts anew unshown: step 6's, of every view (`paths_lasting`).
pub open spec fn lasting_views(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) ==> {
        let j = led_of(run, units, k).0.who[c];
        all_lasting(h, cfg, ls[j], whole_of(run, units, k)[j])
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A slot open after a unit that had its life before was open before it.
#[verifier::spinoff_prover]
pub proof fn lemma_was_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        open_led(run, units, i, c),
{
    hide(server_ok_run);
    lemma_open_any(h, cfg, run, units, i, c);
}

pub proof fn lemma_tps_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k <= units.len(),
    ensures
        tps_as(led_of(run, units, k).0, ls),
    decreases units.len() - k,
{
    if k < units.len() {
        lemma_tps_upto(h, cfg, ls, run, units, k + 1);
        lemma_tps_back(h, cfg, ls, run, units, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flight_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        open_led(run, units, k, c),
        lasting_views(h, cfg, ls, run, units),
    ensures
        flight_view(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    lemma_paths_flights(h, cfg, ls, run, units, k, c);
    reveal(flight_view);
}

proof fn lemma_flight_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        flight_view(h, cfg, ls, run, units, k, c),
    ensures
        addrs_apart(run[k].slots[c].addrs),
{
    reveal(flight_view);
}

/// The windows of `carried`.
#[verifier::spinoff_prover]
proof fn lemma_told_windows(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        win_all(h, a, s, m),
        addrs_apart(m),
    ensures
        windows_told(h, a, s, m),
{
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies s.v.cc.contains_key(q) && s.v.cc[q].cwnd == cc(h, a, m[q]).cwnd by {
        assert(same_cwnd(cc(h, a, m[q]), s.v.cc[q]));
    }
}

/// The round trips and the windows of `carried`.
#[verifier::spinoff_prover]
proof fn lemma_carried_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        carried(h, cfg, ls, run, units, k, c),
        flight_view(h, cfg, ls, run, units, k, c),
    ensures
        rtt_view(h, cfg, ls, run, units, k, c),
        told_view(h, cfg, ls, run, units, k, c),
{
    let j = led_of(run, units, k).0.who[c];
    let (a, s, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs);
    lemma_flight_apart(h, cfg, ls, run, units, k, c);
    lemma_carried_rtt(h, cfg, ls, run, units, k, c);
    assert(win_all(h, a, s, m)) by {
        reveal(carried);
    }
    lemma_told_windows(h, a, s, m);
}

/// The round trips, the bytes in flight and the windows, at view `k`.
#[verifier::opaque]
pub open spec fn view_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& rtt_view(h, cfg, ls, run, units, k, c)
    &&& flight_view(h, cfg, ls, run, units, k, c)
    &&& told_view(h, cfg, ls, run, units, k, c)
}

/// One view.
#[verifier::spinoff_prover]
proof fn lemma_view_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        lasting_views(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        open_led(run, units, k, c),
        carried(h, cfg, ls, run, units, k, c),
    ensures
        view_told(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    lemma_tps_upto(h, cfg, ls, run, units, k);
    lemma_flight_at(h, cfg, ls, run, units, k, c);
    lemma_carried_view(h, cfg, ls, run, units, k, c);
    reveal(view_told);
}

/// The round trips, the bytes in flight and the windows of every path of every open slot at every view (`view_told`). Premises: `paths_all`'s of the
/// units that are not yet proved (`dg_held`, `open_carried`). Step 6's `lasting_views` is `paths_lasts::lemma_lasting_views`.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_views(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
    ensures
        forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) ==> view_told(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    crate::paths_lasts::lemma_lasting_views(h, cfg, ls, run, units);
    lemma_paths_carried(h, cfg, ls, run, units);
    assert forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) implies view_told(h, cfg, ls, run, units, k, c) by {
        lemma_view_at(h, cfg, ls, run, units, k, c);
    }
}

/// ... so the windows are `paths_fits_run::told_views`, which `data_fits` and `grows_met` ask.
#[verifier::spinoff_prover]
pub proof fn lemma_views_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
    ensures
        told_views(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    lemma_paths_views(h, cfg, ls, run, units);
    reveal(told_views);
    assert forall|k: int, c: ConnId|
        0 <= k <= units.len() && led_of(run, units, k).0.who.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies #[trigger] told_view(
        h, cfg, ls, run, units, k, c) by {
        assert(open_led(run, units, k, c));
        reveal(view_told);
    }
}

// =====================================================================================================================
// A life that has sent nothing in flight: a connection's first unit
// =====================================================================================================================

/// At a view where the life has sent nothing in flight, recovery has taken no sample and the acts have none: every path's round trip is
/// the initial one (RFC 9002 §5.2).
#[verifier::spinoff_prover]
proof fn lemma_unsent_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 < k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        open_led(run, units, k, c),
        flights(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts).len() == 0,
    ensures
        rtt_view(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let s = run[k];
    assert(world_ok(s, w) && recs_told(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let (a, m, r) = (fs[j], s.slots[c].addrs, s.slots[c].q.h3s.conn.ld);
    lemma_whole_flights(h, w.ls, fs, j);
    assert(ld_ok(r) && sents(r.steps).len() == 0) by {
        reveal(tied);
    }
    lemma_unsent_rtt(r, r.steps.len() as int);
    lemma_paths_load(h, cfg, ls, run, units, k, c);
    assert(rtt_told(h, cfg, ls[j], a, r.now_state(), m)) by {
        reveal(rtt_told);
        assert forall|q: PathId| #[trigger] m.contains_key(q) implies r.now_state().v.rtt.contains_key(path_slot(q))
            && r.now_state().v.cc.contains_key(path_slot(q)) && r.now_state().v.rtt[path_slot(q)] == rtt(h, cfg, ls[j], a, m[q]) by {
            assert(none_to(h, a, m[q])) by {
                assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts implies pkts(h, a)[i].to != m[q] by {
                    let f = lemma_pkt_flown(h, a, i);
                }
            }
            lemma_unmet_rtt(h, cfg, ls[j], a, m[q]);
        }
    }
    reveal(rtt_view);
}

/// A connection's first unit leaves its round trips told: it sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c),
    ensures
        rtt_kept_at(h, cfg, ls, run, units, i, c),
{
    hide(server_ok_run);
    if open_led(run, units, i + 1, c) {
        let (old, u, new) = (run[i], units[i], run[i + 1]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
        let j = w2.who[c];
        lemma_unit_at(h, cfg, run, units, i);
        assert(!old.slots.contains_key(c) && new.slots.contains_key(c) && j >= w.ls.len() && 0 <= j < w2.ls.len() && unit_ok(old, u, new)) by {
            reveal(unit_at);
            assert(new.slots.dom().contains(c));
            assert(!old.slots.dom().contains(c));
        }
        assert(!(u is Transmit));
        lemma_unit_acts(h, old, u, new, w, w2, j);
        assert(w2.ls[j].acts.skip(0) =~= w2.ls[j].acts);
        lemma_unsent_view(h, cfg, ls, run, units, i + 1, c);
    }
}

// =====================================================================================================================
// A unit that hears nothing
// =====================================================================================================================

/// An act that recovery's steps or a quiet unit make: no packet opened, and no path forgotten.
pub open spec fn flat(y: Act) -> bool {
    !(y is Opened || y is Dropped)
}

/// Every act of `s` is flat.
#[verifier::opaque]
pub open spec fn all_flat(s: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> flat(#[trigger] s[i])
}

/// No packet is opened from the `n`th act of `s` on.
#[verifier::opaque]
spec fn unopened(s: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < s.len() ==> !((#[trigger] s[i]) is Opened)
}

/// Acts that are no packet opened move a round trip only by `Persist`, so what is equal stays equal.
#[verifier::spinoff_prover]
pub proof fn lemma_rtt_cong(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, to: Addr)
    requires
        rtt(h, cfg, l, a, to) == rtt(h, cfg, l, b, to),
        forall|i: int| 0 <= i < ys.len() ==> flat(#[trigger] ys[i]),
    ensures
        rtt(h, cfg, l, a + ys, to) == rtt(h, cfg, l, b + ys, to),
    decreases ys.len(),
{
    hide(rtt);
    if ys.len() == 0 {
        assert(a + ys =~= a);
        assert(b + ys =~= b);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies flat(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rtt_cong(h, cfg, l, a, b, zs, to);
        assert(flat(ys[ys.len() - 1]));
        assert(a + ys =~= (a + zs).push(ys.last()));
        assert(b + ys =~= (b + zs).push(ys.last()));
        lemma_mute_push(h, cfg, l, a + zs, ys.last(), to);
        lemma_mute_push(h, cfg, l, b + zs, ys.last(), to);
    }
}

/// Recovery's steps forget no path and open no packet.
#[verifier::spinoff_prover]
pub proof fn lemma_run_flat(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
    ensures
        all_flat(run_acts(r, m, i, j)),
    decreases j - i,
{
    reveal(all_flat);
    if i < j {
        lemma_run_flat(r, m, i, j - 1);
        let (p, ys) = (run_acts(r, m, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
        assert(run_acts(r, m, i, j) == p + ys);
        lemma_step_flat(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m);
        assert forall|v: int| 0 <= v < (p + ys).len() implies flat(#[trigger] (p + ys)[v]) by {
            if v < p.len() {
                assert((p + ys)[v] == p[v]);
            } else {
                assert((p + ys)[v] == ys[v - p.len()]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_flat(a: LdState, act: LdAct, b: LdState, m: Map<PathId, Addr>)
    ensures
        forall|v: int| 0 <= v < step_acts(a, act, b, m).len() ==> flat(#[trigger] step_acts(a, act, b, m)[v]),
{
    let ys = step_acts(a, act, b, m);
    if let LdAct::Pump { mad, .. } = act {
        if a.v.backlog.len() > 0 {
            let x = a.v.backlog[0];
            crate::home_cc::lemma_persist_kind(b.v, x, mad, m, x.records.len() as int);
            let ps = persist_acts(b.v, x, mad, m, x.records.len() as int);
            assert forall|v: int| 0 <= v < ys.len() implies flat(#[trigger] ys[v]) by {
                if v > 0 && ys.len() > 1 {
                    assert(ys[v] == ps[v - 1]);
                }
            }
        }
    }
}

/// `p` is `b` with acts that leave the round trip as `q` does after `b`.
spec fn told_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: Seq<Act>, b: Seq<Act>, q: Seq<Act>, to: Addr) -> bool {
    &&& p.len() >= b.len()
    &&& rtt(h, cfg, l, p, to) == rtt(h, cfg, l, b + q, to)
    &&& unopened(p, b.len() as int)
}

/// The next of the weave: a flat act put, then recovery's `ys`.
#[verifier::spinoff_prover]
proof fn lemma_told_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: Seq<Act>, b: Seq<Act>, q: Seq<Act>, x: Act, ys: Seq<Act>, to: Addr)
    requires
        told_of(h, cfg, l, p, b, q, to),
        flat(x),
        all_flat(ys),
    ensures
        told_of(h, cfg, l, put(p, x) + ys, b, q + ys, to),
{
    hide(rtt);
    let z = put(p, x);
    assert(told_of(h, cfg, l, z, b, q, to)) by {
        if z != p {
            let y = moved(p, x);
            assert(z == p.push(y) && flat(y));
            lemma_mute_push(h, cfg, l, p, y, to);
            reveal(unopened);
            assert forall|i: int| b.len() <= i < z.len() implies !((#[trigger] z[i]) is Opened) by {
                if i < p.len() {
                    assert(z[i] == p[i]);
                }
            }
        }
    }
    lemma_told_add(h, cfg, l, z, b, q, ys, to);
}

/// Recovery's `ys` after what was told.
#[verifier::spinoff_prover]
proof fn lemma_told_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: Seq<Act>, b: Seq<Act>, q: Seq<Act>, ys: Seq<Act>, to: Addr)
    requires
        told_of(h, cfg, l, p, b, q, to),
        all_flat(ys),
    ensures
        told_of(h, cfg, l, p + ys, b, q + ys, to),
{
    hide(rtt);
    assert(forall|i: int| 0 <= i < ys.len() ==> flat(#[trigger] ys[i])) by {
        reveal(all_flat);
    }
    lemma_rtt_cong(h, cfg, l, p, b + q, ys, to);
    assert((b + q) + ys =~= b + (q + ys));
    assert(unopened(p + ys, b.len() as int)) by {
        reveal(unopened);
        assert forall|i: int| b.len() <= i < (p + ys).len() implies !((#[trigger] (p + ys)[i]) is Opened) by {
            if i < p.len() {
                assert((p + ys)[i] == p[i]);
            } else {
                assert((p + ys)[i] == ys[i - p.len()]);
                assert(flat(ys[i - p.len()]));
            }
        }
    }
}

/// The weave of a quiet unit's acts, all of them flat: the round trips are those of the steps' acts alone.
#[verifier::spinoff_prover]
proof fn lemma_weave_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, to: Addr)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        b.len() > 0,
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]),
    ensures
        0 <= o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        told_of(h, cfg, l, weave(r, m, tx, o, b, xs, n), b, run_acts(r, m, o, stop(r, tx, o, xs, n)), to),
    decreases n,
{
    hide(rtt);
    hide(nth_mark);
    hide(run_acts);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(0 <= o) by {
        reveal(starts_at);
    }
    let k = stop(r, tx, o, xs, n);
    if n == 0 {
        let ys = run_acts(r, m, o, k);
        let e = Seq::<Act>::empty();
        lemma_run_flat(r, m, o, k);
        assert(told_of(h, cfg, l, b, b, e, to)) by {
            assert(b + e =~= b);
            reveal(unopened);
        }
        lemma_told_add(h, cfg, l, b, b, e, ys, to);
        assert(e + ys =~= ys);
    } else {
        lemma_weave_told(h, cfg, l, r, m, tx, o, b, xs, n - 1, to);
        let j = stop(r, tx, o, xs, n - 1);
        let p = weave(r, m, tx, o, b, xs, n - 1);
        let x = xs[n - 1];
        let ys = run_acts(r, m, j, k);
        assert(flat(x));
        lemma_run_flat(r, m, j, k);
        lemma_run_split(r, m, o, j, k);
        lemma_told_next(h, cfg, l, p, b, run_acts(r, m, o, j), x, ys, to);
    }
}

/// ... and the steps after the last act.
#[verifier::spinoff_prover]
proof fn lemma_woven_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, to: Addr)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]),
    ensures
        told_of(h, cfg, l, woven(r, m, tx, o, b, xs), b, run_acts(r, m, o, r.steps.len() as int), to),
{
    hide(rtt);
    hide(nth_mark);
    hide(run_acts);
    hide(weave);
    let n = xs.len() as int;
    lemma_weave_told(h, cfg, l, r, m, tx, o, b, xs, n, to);
    let (j, k) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    let p = weave(r, m, tx, o, b, xs, n);
    let ys = run_acts(r, m, j, k);
    lemma_run_flat(r, m, j, k);
    lemma_run_split(r, m, o, j, k);
    lemma_told_add(h, cfg, l, p, b, run_acts(r, m, o, j), ys, to);
}

/// Each path of a batch that waits for the controller has an address.
#[verifier::spinoff_prover]
pub proof fn lemma_batch_known(h: Seq<Ev>, r: LdRun, fs: Seq<crate::recs::Flown>, m: Map<PathId, Addr>, i: int)
    requires
        ld_ok(r),
        tied(sents(r.steps), fs, m),
        addrs_apart(m),
        0 <= i <= r.steps.len(),
    ensures
        batch_known(r.at(i).v, m),
{
    let v = r.at(i).v;
    if v.backlog.len() > 0 {
        assert forall|j: int| 0 <= j < v.backlog[0].records.len() implies m.contains_key((#[trigger] v.backlog[0].records[j]).path) by {
            let x = lemma_batch_sent(r, i, 0, j);
            assert(recorded(sents(r.steps)[x], fs[x], m)) by {
                reveal(tied);
            }
            let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == fs[x].to && quic::api_spec::ld_sent::carries(sents(r.steps)[x], fs[x].p, path_slot(q), fs[x].t);
            crate::paths_calm::lemma_own_slot(m, q);
            assert(path_slot(q) == q) by {
                assert(q < 16u64);
                assert(q % 16u64 == q) by (bit_vector)
                    requires
                        q < 16u64,
                ;
            }
        }
    }
}

/// What a unit that hears nothing is to slot `c`, open after it: the steps from `e` to `r` are calm, and the acts are `b` with flat ones
/// woven in.
#[verifier::opaque]
pub open spec fn quiet_at(h: Seq<Ev>, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>) -> bool {
    let o = e.steps.len() as int;
    &&& starts_at(h, r, tx, o, b, xs, m)
    &&& b.len() > 0
    &&& r.at(o) == e.now_state()
    &&& addrs_apart(m)
    &&& forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v])
    &&& forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Named) && !(r.steps[v].act is Acked)
}

/// The slot of a unit that hears nothing: its recovery takes calm steps, its addresses stay, and the life's new acts are flat.
#[verifier::spinoff_prover]
proof fn lemma_quiet_slot_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        world_ok(new, w2),
        slots_on_paths(old),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !hears(old, u, new, c),
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
            &&& m == old.slots[c].addrs
            &&& addrs_apart(m)
            &&& forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v])
            &&& forall|v: int| e.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Named) && !(r.steps[v].act is Acked)
        }),
{
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    assert(new.slots.contains_key(c)) by {
        assert(w2.who.dom().contains(c));
    }
    lemma_unit_quiet(old, u, new, c);
    lemma_more_quiet(old, u, new, w, w2, c);
    assert forall|v: int| 0 <= v < xs.len() implies flat(#[trigger] xs[v]) by {
        if !(u is Observe && u->e is Clock) {
            assert(crate::home_run::sent_or_said(xs[v]));
        }
    }
    assert(quiet_on(old.slots[c], new.slots[c]));
    assert(m == old.slots[c].addrs);
    assert(addrs_apart(m)) by {
        reveal(slots_on_paths);
        assert(old.slots.dom().contains(c));
    }
    assert forall|v: int| o <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Named) && !(r.steps[v].act is Acked) by {
        reveal(crate::home_run::hushed);
    }
}

/// Entries that are no packet's take no step of recovery but those no frame decides.
proof fn lemma_unfed_idle(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() ==> !((#[trigger] b[k]) is Got),
    ensures
        ld_idle(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() > i {
        let z = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, z, i, now) && #[trigger] entry_ran(m, n, z, b.last(), now);
        assert forall|k: int| i <= k < z.len() implies !((#[trigger] z[k]) is Got) by {
            assert(z[k] == b[k]);
        }
        lemma_unfed_idle(o, m, z, i, now);
        assert(!(b[b.len() - 1] is Got));
        lemma_idle_cat(o, m, n);
    }
}

/// ... and their acts are flat.
proof fn lemma_unfed_flat(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n <= k <= log.len(),
        forall|v: int| n <= v < k ==> !((#[trigger] log[v]) is Got) && !(log[v] is Bad),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> flat(#[trigger] log_acts(log, n, k, at, r, m)[v]),
    decreases k,
{
    if k > n {
        lemma_unfed_flat(log, n, k - 1, at, r, m);
        assert(!(log[k - 1] is Got) && !(log[k - 1] is Bad));
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|v: int| 0 <= v < ys.len() implies flat(#[trigger] ys[v]) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                assert(ys[v] == act_of(log[k - 1], at, r, crate::exact::seen_acts(log, n, log[k - 1], m)));
            }
        }
    }
}

/// The connection of a pump that keeps no datagram: no packet enters its log, and recovery takes no sample and starts no estimator.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfed_pump(a: SpecQuicServer, now: u64, r: SpecRand, b: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(a, now, r, b, ev, prog),
        a.h3s.conn.v_phase_spec() is Open && b.h3s.conn.v_phase_spec() is Open,
        a.stash is None,
    ensures
        a.log.len() <= b.log.len(),
        forall|k: int| a.log.len() <= k < b.log.len() ==> !((#[trigger] b.log[k]) is Got) && !(b.log[k] is Bad),
        forall|v: int| a.h3s.conn.ld.steps.len() <= v < b.h3s.conn.ld.steps.len() ==> !((#[trigger] b.h3s.conn.ld.steps[v]).act is Sample)
            && !(b.h3s.conn.ld.steps[v].act is Reset) && !(b.h3s.conn.ld.steps[v].act is Named) && !(b.h3s.conn.ld.steps[v].act is Acked),
{
    assert(log_by(a.log, b.log, stashed(a), r.tls)) by {
        reveal(pump_step);
    }
    assert(a.log.len() <= b.log.len() && forall|k: int| a.log.len() <= k < b.log.len() ==> !((#[trigger] b.log[k]) is Got) && !(b.log[k] is Bad)) by {
        reveal(log_by);
        reveal(log_ext);
        assert forall|k: int| a.log.len() <= k < b.log.len() implies !((#[trigger] b.log[k]) is Got) && !(b.log[k] is Bad) by {
            assert(heard(b.log[k], a.log.len(), stashed(a), r.tls));
        }
    }
    let v1 = lemma_ran_pump(a, now, r, b, ev, prog);
    let (e, x, y) = (a.h3s.conn.ld, v1.h3s.conn.ld, b.h3s.conn.ld);
    assert(calm(e, x)) by {
        reveal(quic::conn::conn_ld_pumped);
        lemma_calm_refl(e);
        if x != e {
            lemma_calm_pumped(e, x, a.h3s.conn.v_peer_mad_spec());
        }
    }
    lemma_calm_hushed(e, x);
    assert(ld_idle(x, y)) by {
        lemma_unfed_idle(x, y, b.log, v1.log.len(), clamped(now, v1.h3s.conn.now));
    }
    assert(x.steps.len() <= y.steps.len() && y.steps.take(x.steps.len() as int) == x.steps && forall|v: int|
        x.steps.len() <= v < y.steps.len() ==> no_frames((#[trigger] y.steps[v]).act)) by {
        reveal(ld_idle);
    }
    assert forall|v: int| e.steps.len() <= v < y.steps.len() implies !((#[trigger] y.steps[v]).act is Sample) && !(y.steps[v].act is Reset) && !(y.steps[v].act is Named) && !(y.steps[v].act is Acked) by {
        if v < x.steps.len() {
            assert(y.steps.take(x.steps.len() as int)[v] == x.steps[v]);
            reveal(hushed);
            assert(!(x.steps[v].act is Sample) && !(x.steps[v].act is Reset) && !(x.steps[v].act is Named) && !(x.steps[v].act is Acked));
        } else {
            reveal(no_frames);
            assert(no_frames(y.steps[v].act));
        }
    }
}

/// `lemma_quiet_slot_acts` of the slot a pump served that keeps no datagram.
#[verifier::spinoff_prover]
proof fn lemma_pump_slot_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        slots_on_paths(old),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        old.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        hears(old, u, new, c),
        idle_pump(old, u, c),
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
            &&& m == old.slots[c].addrs
            &&& addrs_apart(m)
            &&& forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v])
            &&& forall|v: int| e.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Named) && !(r.steps[v].act is Acked)
        }),
{
    let j = w.who[c];
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    lemma_pumped_is(old, u, new);
    let (e, ev, prog) = pumped(old, u, new);
    assert(e == c) by {
        reveal(hears);
    }
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    lemma_unfed_pump(a, now, rnd, b, ev, prog);
    assert(new.slots[c].addrs == old.slots[c].addrs);
    assert(addrs_apart(old.slots[c].addrs)) by {
        reveal(slots_on_paths);
        assert(old.slots.dom().contains(c));
    }
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let ys = heard_more(w.ls[j], a.log, b.log, at, draw_ix(old.hist));
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs == ys + ss);
    lemma_unfed_flat(b.log, a.log.len() as int, b.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len());
    assert forall|v: int| 0 <= v < xs.len() implies flat(#[trigger] xs[v]) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
            assert(is_said(ss[v - ys.len()]));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_quiet_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        !hears(run[i], units[i], run[i + 1], c) || idle_pump(run[i], units[i], c),
    ensures
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, i).0.who[c];
            let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            &&& quiet_at(h, e, r, m, units[i] is Transmit, b, xs)
            &&& whole_of(run, units, i + 1)[j] == strayed(run[i], units[i], run[i + 1], c, woven(r, m, units[i] is Transmit, e.steps.len() as int, b, xs))
            &&& xs == led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int)
        }),
{
    hide(server_ok_run);
    reveal(quiet_at);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2) && slots_on_paths(old)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let j = w.who[c];
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    if !hears(old, u, new, c) {
        lemma_quiet_slot_acts(h, old, u, new, w, w2, c);
    } else {
        lemma_pump_slot_acts(h, old, u, new, w, w2, c);
    }
    lemma_quiet_whole(h, cfg, run, units, i, c, r, m, u is Transmit, o, b, xs);
    xs
}

/// The act that says where the connection is stands after a packet opened: a unit that opened none adds none.
#[verifier::spinoff_prover]
proof fn lemma_quiet_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]),
        whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]] == strayed(run[i], units[i], run[i + 1], c,
            crate::fits_run::roaded(run[i], run[i + 1], c, woven(r, m, tx, o, b, xs), b.len() as int)),
    ensures
        whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]] == strayed(run[i], units[i], run[i + 1], c, woven(r, m, tx, o, b, xs)),
{
    hide(woven);
    let (old, new) = (run[i], run[i + 1]);
    let wv = woven(r, m, tx, o, b, xs);
    lemma_woven_told(h, cfg, arbitrary(), r, m, tx, o, b, xs, arbitrary());
    if on_road(old, new, c) {
        assert(forall|v: int| b.len() <= v < wv.len() ==> !((#[trigger] wv[v]) is Opened)) by {
            reveal(unopened);
        }
        lemma_pathed_still(new.hist, wv, b.len() as int, road(old, c), road(new, c));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_quiet_rtt_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>)
    requires
        quiet_at(h, e, r, m, tx, b, xs),
        rtt_told(h, cfg, l, b, e.now_state(), m),
    ensures
        rtt_told(h, cfg, l, woven(r, m, tx, e.steps.len() as int, b, xs), r.now_state(), m),
{
    reveal(quiet_at);
    reveal(rtt_told);
    let o = e.steps.len() as int;
    let k = r.steps.len() as int;
    let a2 = woven(r, m, tx, o, b, xs);
    assert(ld_ok(r) && 0 <= o <= k && tied(sents(r.steps), flights(h, b) + flights(h, xs), m)) by {
        reveal(starts_at);
    }
    assert(r.at(k) == r.now_state());
    assert forall|v: int| o <= v < k implies batch_known(#[trigger] r.at(v).v, m) by {
        lemma_batch_known(h, r, flights(h, b) + flights(h, xs), m, v);
    }
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies r.now_state().v.rtt.contains_key(path_slot(q)) && r.now_state().v.cc.contains_key(path_slot(q))
        && r.now_state().v.rtt[path_slot(q)] == rtt(h, cfg, l, a2, m[q]) by {
        lemma_quiet_rtt_path(h, cfg, l, e, r, m, tx, b, xs, q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_rtt_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>, q: PathId)
    requires
        quiet_at(h, e, r, m, tx, b, xs),
        rtt_told(h, cfg, l, b, e.now_state(), m),
        ld_ok(r),
        forall|v: int| e.steps.len() <= v < r.steps.len() ==> batch_known(#[trigger] r.at(v).v, m),
        m.contains_key(q),
    ensures
        r.now_state().v.rtt.contains_key(path_slot(q)) && r.now_state().v.cc.contains_key(path_slot(q)),
        r.now_state().v.rtt[path_slot(q)] == rtt(h, cfg, l, woven(r, m, tx, e.steps.len() as int, b, xs), m[q]),
{
    hide(woven);
    hide(rtt);
    hide(run_acts);
    hide(batch_known);
    reveal(quiet_at);
    reveal(rtt_told);
    let o = e.steps.len() as int;
    let k = r.steps.len() as int;
    assert(0 <= o <= k) by {
        reveal(starts_at);
    }
    let z = path_slot(q);
    assert(z == q) by {
        assert(q < 16u64);
        assert(q % 16u64 == q) by (bit_vector)
            requires
                q < 16u64,
        ;
    }
    assert(e.now_state().v.cc.contains_key(z) && e.now_state().v.rtt[z] == rtt(h, cfg, l, b, m[q]));
    assert(r.at(o).v.rtt.contains_key(z) && r.at(o).v.cc.contains_key(z));
    lemma_paths_calm_range(h, cfg, l, b, r, o, k, m, z);
    assert(r.at(k) == r.now_state());
    lemma_woven_told(h, cfg, l, r, m, tx, o, b, xs, m[q]);
    assert(r.now_state().v.rtt.contains_key(z)) by {
        if o < k {
            quic::api_spec::ld_fate::lemma_fit(r, k - 1);
            assert(r.at(k).v.cc.dom().contains(z));
        }
    }
}

/// `lemma_quiet_rtt_told` of the acts as written.
#[verifier::spinoff_prover]
proof fn lemma_quiet_rtt_written(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, e: LdRun, r: LdRun, m: Map<PathId, Addr>,
    tx: bool, b: Seq<Act>, xs: Seq<Act>)
    requires
        quiet_at(h, e, r, m, tx, b, xs),
        rtt_told(h, cfg, l, b, e.now_state(), m),
    ensures
        rtt_told(h, cfg, l, strayed(old, u, new, c, woven(r, m, tx, e.steps.len() as int, b, xs)), r.now_state(), m),
{
    hide(woven);
    hide(strayed);
    let w = woven(r, m, tx, e.steps.len() as int, b, xs);
    lemma_quiet_rtt_told(h, cfg, l, e, r, m, tx, b, xs);
    crate::paths_carry::lemma_strayed_same(h, cfg, l, old, u, new, c, w);
    let y = strayed(old, u, new, c, w);
    let s = r.now_state();
    assert(rtt_told(h, cfg, l, y, s, m)) by {
        reveal(rtt_told);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(path_slot(p)) && s.v.cc.contains_key(path_slot(p))
            && s.v.rtt[path_slot(p)] == rtt(h, cfg, l, y, m[p]) by {
            assert(rtt(h, cfg, l, y, m[p]) == rtt(h, cfg, l, w, m[p]));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_quiet_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        !hears(run[i], units[i], run[i + 1], c) || idle_pump(run[i], units[i], c),
        open_led(run, units, i + 1, c),
        rtt_view(h, cfg, ls, run, units, i, c),
    ensures
        rtt_view(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    hide(woven);
    let xs = lemma_quiet_facts(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let b = whole_of(run, units, i)[j];
    reveal(rtt_view);
    lemma_quiet_rtt_written(h, cfg, ls[j], run[i], units[i], run[i + 1], c, e, r, m, units[i] is Transmit, b, xs);
}

} // verus!
