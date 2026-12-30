//! The window grows only where it was used (`master::grows_met`; RFC 9002 §7.8), of every life of a run, however many paths its client
//! has used (row mm-rec-paths): `paths_met::lemma_unit_grows` along the run. It takes what `paths_fits_run` takes, `told_views`: the window loss recovery keeps of each path is the one the acts have (`paths_fits::windows_told`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::exact::*;
use crate::fated::*;
use crate::fits_run::{lemma_open_any, lemma_open_polled, lemma_unit_unsent, roaded};
use crate::flushed::{poll_goes_on, polls_end, spent_at};
use crate::home::*;
use crate::home_ack::*;
use crate::home_full::*;
use crate::home_room::lemma_has_rs;
use crate::home_rtt::*;
use crate::home_unit::*;
use crate::home_used::{lemma_burst_of, lemma_hushed_deaf, lemma_unit_flights, midst};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::home_end::lemma_ends_start;
use crate::paths_kept::lemma_whole_step;
use crate::recovered::chain_of;
#[cfg(verus_keep_ghost)]
use crate::roads::lemma_pathed_all;
#[cfg(verus_keep_ghost)]
use crate::pathed::{lemma_pathed_judged, lemma_pathed_still, lemma_turned_last, on_road, pathed, road, turned};
use crate::paths_fits::windows_told;
use crate::paths_fits_run::{told_view, told_views};
use crate::paths_load::lemma_paths_load;
use crate::paths_met::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_frames::{ld_idle, of_kind, no_frames};
use quic::api_spec::ld_path::lemma_frames_unlimited;
use quictls::api_spec::qs_ran::{ack_tp_in, entry_ran, log_ran};
use quictls::glue::TlsCall;
use quic::api_spec::ld_run::clamped;
use crate::wrote::*;
use quic::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::{lemma_went_marked, one_marked};

verus! {

/// What the run is asked: and each life's packets are numbered apart.
pub open spec fn grow_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& polls_end(run, units, 0, units.len() as int)
    &&& told_views(h, cfg, ls, run, units)
    &&& forall|j: int| 0 <= j < ls.len() ==> apart_all(pkts(h, #[trigger] whole_of(run, units, units.len() as int)[j]))
}

/// What the slot `c` has at view `k`.
#[verifier::opaque]
pub open spec fn slot_grown(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let (s, a) = (run[k].slots[c], whole_of(run, units, k)[j]);
    &&& paths_met(h, cfg, ls[j], a, s.q.h3s.conn.ld.now_state(), s.addrs, !midst(units, k, c))
    &&& s.q.h3s.conn.ld.now_state().v.burst_sent <= burst_most(h, a)
}

/// At view `k`, of life `j`.
#[verifier::opaque]
pub open spec fn view_grown(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int) -> bool {
    &&& all_grown(h, cfg, ls[j], whole_of(run, units, k)[j])
    &&& forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
        ==> slot_grown(h, cfg, ls, run, units, k, c)
}

// =====================================================================================================================
// What a view gives
// =====================================================================================================================

/// The slot's addresses, and what its recovery sent, at view `k`.
proof fn lemma_view_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (r, a, m) = (run[k].slots[c].q.h3s.conn.ld, whole_of(run, units, k)[j], run[k].slots[c].addrs);
            &&& crate::slot_paths::addrs_apart(m)
            &&& ld_ok(r) && tied(sents(r.steps), flights(h, a), m) && sents(r.steps).len() == flights(h, a).len()
        }),
{
    hide(server_ok_run);
    let (s, w, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    if k == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(world_ok(s, w) && recs_told(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len() && strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    lemma_whole_flights(h, w.ls, fs, j);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    assert(s.slots.dom().contains(c));
    assert(crate::slot_paths::addrs_apart(s.slots[c].addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
}

/// The acts at view `k` begin those at the end: their packets are numbered apart.
proof fn lemma_view_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < ls.len(),
    ensures
        apart_all(pkts(h, whole_of(run, units, k)[j])),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_wholes_upto(h, cfg, run, units, k, n);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let (a, b) = (whole_of(run, units, k)[j], whole_of(run, units, n)[j]);
    assert(a.is_prefix_of(b)) by {
        reveal(wholes);
    }
    lemma_pkts_cat(h, a, b.skip(a.len() as int));
    assert(a + b.skip(a.len() as int) =~= b);
    assert(pkts(h, a).is_prefix_of(pkts(h, b))) by {
        assert(pkts(h, b).take(pkts(h, a).len() as int) =~= pkts(h, a));
    }
    lemma_apart_first(pkts(h, a), pkts(h, b));
}

/// The window to each path's address at view `k` is recovery's.
proof fn lemma_view_weighs(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        told_views(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            weighs_paths(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state().v, run[k].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (a, v, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state().v, run[k].slots[c].addrs);
    lemma_paths_load(h, cfg, ls, run, units, k, c);
    assert(told_view(h, cfg, ls, run, units, k, c)) by {
        reveal(told_views);
    }
    lemma_view_tied(h, cfg, run, units, k, c);
    assert forall|q: PathId| #[trigger] m.contains_key(q) && v.cc.contains_key(path_slot(q)) implies flight_bytes(h, cfg, ls[j], a, m[q])
        == v.cc[path_slot(q)].bytes_in_flight && cc(h, a, m[q]).cwnd == v.cc[path_slot(q)].cwnd by {
        vstd::arithmetic::div_mod::lemma_small_mod(q as nat, quic::path::MAX_PATHS as nat);
    }
}

/// What the slot had of a path before the unit holds of the addresses it has after it: a packet went only to a path both name.
proof fn lemma_paths_widen(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, e: LdRun, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, spent: bool)
    requires
        ld_ok(e),
        tied(sents(e.steps), flights(h, b), m0),
        tied(sents(r.steps), flights(h, g), m),
        r.steps.take(e.steps.len() as int) == e.steps,
        e.steps.len() <= r.steps.len(),
        flights(h, b).is_prefix_of(flights(h, g)),
        sents(e.steps).len() == flights(h, b).len(),
        crate::slot_paths::addrs_apart(m0),
        crate::slot_paths::addrs_apart(m),
        paths_met(h, cfg, l, b, e.now_state(), m0, spent),
    ensures
        paths_met(h, cfg, l, b, e.now_state(), m, spent),
{
    reveal(paths_met);
    let s = e.now_state();
    assert(sents(e.steps).is_prefix_of(sents(r.steps))) by {
        crate::paths_fits::lemma_sents_prefix(r.steps, e.steps.len() as int);
    }
    assert forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(s, path_slot(q)) implies met_to(h, cfg, l, b, m[q]) && (spent ==> just_to(h, cfg, l, b, m[q])) by {
        let x = m[q];
        if flown_to(h, b, x) {
            let i = choose|i: int| 0 <= i < flights(h, b).len() && (#[trigger] flights(h, b)[i]).to == x;
            let (fb, fg) = (flights(h, b), flights(h, g));
            assert(fg[i] == fb[i]);
            reveal(tied);
            assert(recorded(sents(e.steps)[i], fb[i], m0));
            assert(sents(r.steps)[i] == sents(e.steps)[i]);
            assert(recorded(sents(r.steps)[i], fg[i], m));
            let p0 = choose|p: PathId| #[trigger] m0.contains_key(p) && m0[p] == fb[i].to && quic::api_spec::ld_sent::carries(sents(e.steps)[i], fb[i].p, path_slot(p), fb[i].t);
            let p1 = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == fg[i].to && quic::api_spec::ld_sent::carries(sents(r.steps)[i], fg[i].p, path_slot(p), fg[i].t);
            vstd::arithmetic::div_mod::lemma_small_mod(p0 as nat, quic::path::MAX_PATHS as nat);
            vstd::arithmetic::div_mod::lemma_small_mod(p1 as nat, quic::path::MAX_PATHS as nat);
            assert(p0 == p1);
            assert(p1 == q);
            assert(m0.contains_key(q) && m0[q] == x);
        } else {
            reveal(met_to);
            reveal(just_to);
            assert(!heard_of(h, b, x)) by {
                if heard_of(h, b, x) {
                    let (k, pn) = choose|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) && left(h, b, k, pn, x);
                    let i = choose|i: int| 0 <= i < flights(h, b).len() && (#[trigger] flights(h, b)[i]).p.kind == k && flights(h, b)[i].p.pn == pn
                        && quic::api_spec::ld_sent::elic(flights(h, b)[i].p) && flights(h, b)[i].to == x;
                }
            }
        }
    }
}

// =====================================================================================================================
// Acts that are not recovery's
// =====================================================================================================================

/// Acts that are not recovery's grow no window.
proof fn lemma_put_grown(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_grown(h, cfg, l, b),
    ensures
        all_grown(h, cfg, l, put_all(b, xs)),
{
    let g = put_all(b, xs);
    let q = |y: Act| may_be(false, false, y);
    lemma_puts_may(xs, false, false);
    lemma_on_put_all(b, xs, q);
    reveal(all_grown);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(g.take(i), k, pn)
        && window_met(h, cfg, l, g.take(i), k, pn)) by {
        if i < b.len() {
            assert(g.take(b.len() as int)[i] == g[i]);
            assert(b[i] == g[i]);
            assert(g.take(i) =~= g.take(b.len() as int).take(i));
        } else {
            assert(q(g[i]));
        }
    }
}

/// The path act put in weighs nothing in a burst.
proof fn lemma_turned_most(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        burst_most(h, turned(a, i, to)) == burst_most(h, a),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    if i == a.len() {
        assert(a.push(Act::Path { to }).drop_last() =~= a);
    } else {
        let c = turned(a.drop_last(), i, to);
        lemma_turned_most(h, a.drop_last(), i, to);
        assert(c.push(a.last()).drop_last() =~= c);
    }
}

pub open spec fn path_act(to: Addr) -> Act {
    Act::Path { to }
}

/// What the acts as the life keeps them have of those woven: the growths, and the burst.
proof fn lemma_roaded_goes(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, a: Seq<Act>, q: spec_fn(Act) -> bool)
    requires
        goes_on(b, a, q),
        forall|to: Addr| q(#[trigger] path_act(to)),
    ensures
        goes_on(b, roaded(old, new, c, a, b.len() as int), q),
        burst_most(h, roaded(old, new, c, a, b.len() as int)) == burst_most(h, a),
{
    reveal(goes_on);
    if on_road(old, new, c) {
        let (from, to, n) = (road(old, c), road(new, c), b.len() as int);
        assert(q(path_act(to)));
        lemma_pathed_all(new.hist, a, n, from, to, q);
        let g = pathed(new.hist, a, n, from, to);
        assert(g.take(n) =~= a.take(n));
        reveal(pathed);
        crate::pathed::lemma_last_opened(a, n);
        let i = crate::pathed::last_opened(a, n);
        if i > 0 {
            lemma_turned_most(h, a, i, to);
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// How such a unit's steps start: from the slot's state before, marking last, its burst counted, and calm, hearing nothing.
#[verifier::spinoff_prover]
proof fn lemma_open_how(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, i).0.who[c];
            run[i].slots[c].q.h3s.conn.ld.now_state().v.burst_sent <= burst_most(h, whole_of(run, units, i)[j])
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let (o, b, xs) = (e.steps.len() as int, whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& w2.who[c] == j && 0 <= j < w.ls.len() <= w2.ls.len()
            &&& starts_at(h, r, units[i] is Transmit, o, b, xs, m)
            &&& whole_of(run, units, i + 1)[j] == roaded(run[i], run[i + 1], c, woven(r, m, units[i] is Transmit, o, b, xs), b.len() as int)
            &&& ld_ok(r) && r.at(o) == e.now_state() && r.steps.take(o) =~= e.steps && o <= r.steps.len()
            &&& marks_last(r, o)
            &&& burst_how(h, units[i] is Transmit, b, xs, r, o)
            &&& midst(units, i, c) ==> forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_open_any(h, cfg, run, units, i, c);
    let j = w.who[c];
    let b = whole_of(run, units, i)[j];
    let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let o = e.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts)) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_has_rs(h, cfg, run, units, i, c);
    lemma_has_rs(h, cfg, run, units, i + 1, c);
    assert(r.at(o) == e.now_state() && r.steps.take(o) =~= e.steps && o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_burst_of(h, old, u, new, w, w2, c, b);
    if midst(units, i, c) {
        lemma_hushed_deaf(r, o);
    }
}

/// A unit on a slot that was there and is open.
#[verifier::spinoff_prover]
proof fn lemma_grown_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, i).0.who[c];
            all_grown(h, cfg, ls[j], whole_of(run, units, i)[j])
        }),
        slot_grown(h, cfg, ls, run, units, i, c),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
        }),
        slot_grown(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let l = ls[j];
    let (b, g) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (e, r, m, m0) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, old.slots[c].addrs);
    let o = e.steps.len() as int;
    let tx = u is Transmit;
    let a = woven(r, m, tx, o, b, xs);
    let (calm, spent) = (midst(units, i, c), !midst(units, i + 1, c));
    assert(e.now_state().v.burst_sent <= burst_most(h, b)) by {
        reveal(slot_grown);
    }
    lemma_open_how(h, cfg, run, units, i, c);
    lemma_view_tied(h, cfg, run, units, i, c);
    lemma_view_tied(h, cfg, run, units, i + 1, c);
    lemma_unit_flights(h, cfg, run, units, i, j);
    assert(tied(sents(r.steps), flights(h, g), m)) by {
        reveal(starts_at);
    }
    // What the unit's steps and acts are.
    if !calm {
        assert(!(u is Transmit && w.who[u->Transmit_slot] == j)) by {
            if u is Transmit && w.who[u->Transmit_slot] == j {
                lemma_unit_at(h, cfg, run, units, i);
                lemma_led_heard(h, cfg, run, units, i);
                assert(unit_ok(old, u, new) && world_ok(old, w)) by {
                    reveal(unit_at);
                }
                assert(old.slots.dom().contains(u->Transmit_slot));
                lemma_transmit_slot(h, cfg, run, units, i, j, c);
            }
        }
        let n = w.ls[j].acts.len() as int;
        lemma_unit_unsent(h, cfg, run, units, i, j, n);
        lemma_no_sent(h, xs);
    }
    if calm && spent {
        lemma_final_marked(run, units, i, c);
    }
    let pred = |y: Act| grows_on(h, g, r, o, m, calm, y);
    lemma_woven_goes(h, r, m, tx, o, b, xs, g, calm);
    assert forall|to: Addr| pred(#[trigger] path_act(to)) by {}
    lemma_roaded_goes(h, old, new, c, b, a, pred);
    lemma_judged_woven(h, r, m, tx, o, b, xs, m);
    assert(all_judged(h, g)) by {
        if on_road(old, new, c) {
            lemma_pathed_judged(h, new.hist, a, b.len() as int, road(old, c), road(new, c));
        }
    }
    lemma_woven_flights(h, r, m, tx, o, b, xs);
    assert(sents(r.steps.take(o)).len() == flights(h, b).len());
    lemma_unit_burst(h, r, m, tx, o, b, xs);
    lemma_view_weighs(h, cfg, ls, run, units, i + 1, c);
    assert(0 <= j < ls.len() && j < w2.ls.len()) by {
        lemma_wholes_upto(h, cfg, run, units, i + 1, i + 1);
    }
    lemma_view_apart(h, cfg, ls, run, units, i + 1, j);
    assert(paths_met(h, cfg, l, b, e.now_state(), m0, !calm)) by {
        reveal(slot_grown);
    }
    assert(flights(h, b).is_prefix_of(flights(h, g))) by {
        assert(flights(h, g).take(flights(h, b).len() as int) =~= flights(h, b));
    }
    lemma_paths_widen(h, cfg, l, b, g, e, r, m0, m, !calm);
    lemma_unit_grows(h, cfg, l, r, m, o, b, xs, g, calm, spent);
    reveal(slot_grown);
}

/// What recovery's history, woven in, sends.
pub proof fn lemma_woven_flights(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    ensures
        flights(h, woven(r, m, tx, o, b, xs)) == flights(h, b) + flights(h, xs),
{
    let a = woven(r, m, tx, o, b, xs);
    lemma_woven_strip(r, m, tx, o, b, xs);
    lemma_strip_cat(b, xs);
    lemma_flights_strip(h, a);
    lemma_flights_strip(h, b + xs);
    lemma_flights_cat(h, b, xs);
}

/// The last poll of a transmit left a mark right and every other path's up.
proof fn lemma_final_marked(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len(),
        midst(units, i, c),
        !midst(units, i + 1, c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        marked_one(run[i + 1].slots[c].q.h3s.conn.ld.now_state().v),
{
    let (old, new) = (run[i], run[i + 1]);
    assert(poll_goes_on(run, units, i, units.len() as int)) by {
        reveal(polls_end);
    }
    assert(spent_at(run, units, i, c));
    lemma_went_marked(old.slots[c].q, old.last_now, new.slots[c].q);
    let v = new.slots[c].q.h3s.conn.ld.now_state().v;
    let p = choose|p: PathId| #[trigger] one_marked(v, p);
    assert(quic::api::recovery::rec_limited(v, p));
}

/// The transmit of the slot the life is led by is of that slot.
proof fn lemma_transmit_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who.contains_key(units[i]->Transmit_slot),
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, i).0.who[units[i]->Transmit_slot] == j,
    ensures
        units[i]->Transmit_slot == c,
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    lemma_led_heard(h, cfg, run, units, i);
    assert(world_ok(run[i], w));
}

/// Acts that send no datagram put no packet in flight.
proof fn lemma_no_sent(h: Seq<Ev>, xs: Seq<Act>)
    requires
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent),
    ensures
        flights(h, xs).len() == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]) is Sent) by {
            assert(ys[v] == xs[v]);
        }
        lemma_no_sent(h, ys);
        assert(!(xs[xs.len() - 1] is Sent));
    }
}

/// A slot that a datagram made: its connection starts with every window not used.
#[verifier::spinoff_prover]
proof fn lemma_grown_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
        }),
        slot_grown(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let l = ls[j];
    let (n, b) = (new.slots[c], Seq::<Act>::empty());
    let (r, m) = (n.q.h3s.conn.ld, n.addrs);
    let xs = w2.ls[j].acts.skip(0);
    let g = whole_of(run, units, i + 1)[j];
    let spent = !midst(units, i + 1, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_wholes_upto(h, cfg, run, units, i + 1, i + 1);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c) && 0 <= j < w2.ls.len() && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    let t = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    assert(u is Datagram);
    assert(!on_road(old, new, c));
    let a = woven(r, m, false, 0, b, xs);
    assert(g == a);
    lemma_unit_unsent(h, cfg, run, units, i, j, 0);
    lemma_no_sent(h, xs);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let z = crate::home_tally::lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unmarked(r, 0)) by {
        reveal(quic::api_spec::ld_gone::paired);
        reveal(unmarked);
    }
    lemma_unmarked_last(r, 0);
    lemma_view_tied(h, cfg, run, units, i + 1, c);
    assert(flights(h, b) =~= Seq::<Flown>::empty());
    assert(tied(sents(r.steps), flights(h, g), m)) by {
        reveal(starts_at);
    }
    let pred = |y: Act| grows_on(h, g, r, 0, m, false, y);
    lemma_woven_goes(h, r, m, false, 0, b, xs, g, false);
    lemma_judged_woven(h, r, m, false, 0, b, xs, m);
    lemma_woven_flights(h, r, m, false, 0, b, xs);
    assert(all_grown(h, cfg, l, b)) by {
        reveal(all_grown);
    }
    assert(paths_met(h, cfg, l, b, r.at(0), m, true)) by {
        reveal(paths_met);
        assert forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.at(0), path_slot(q)) implies met_to(h, cfg, l, b, m[q]) && just_to(h, cfg, l, b, m[q]) by {
            reveal(met_to);
            reveal(just_to);
        }
    }
    // Nothing sent: the burst count is nought.
    assert(r.now_state().v.burst_sent == 0) by {
        assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
        assert(sents(r.steps.take(0)) =~= Seq::empty()) by {
            reveal(sents);
        }
        lemma_unit_sent(r, 0, flights(h, b), flights(h, xs), m);
        lemma_burst_sum(r, 0, r.steps.len() as int);
        lemma_first_count(r);
    }
    lemma_view_weighs(h, cfg, ls, run, units, i + 1, c);
    assert(0 <= j < ls.len());
    lemma_view_apart(h, cfg, ls, run, units, i + 1, j);
    lemma_unit_grows(h, cfg, l, r, m, 0, b, xs, g, false, spent);
    reveal(slot_grown);
}

proof fn lemma_first_count(r: LdRun)
    requires
        ld_ok(r),
    ensures
        r.at(0).v.burst_sent == 0,
{
    reveal(ld_ok);
}

/// A life that no open connection leads: nothing of recovery's more, but for the transmit that ended it.
#[verifier::spinoff_prover]
proof fn lemma_grown_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        j < led_of(run, units, i).0.ls.len() ==> view_grown(h, cfg, ls, run, units, i, j),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
    ensures
        all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    assert(all_grown(h, cfg, ls[j], b)) by {
        if j >= w.ls.len() {
            reveal(all_grown);
        } else {
            reveal(view_grown);
        }
    }
    if ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_ends_shape(h, old, u, new, w, w2, fs, j);
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open);
        assert(slot_grown(h, cfg, ls, run, units, i, c)) by {
            reveal(view_grown);
        }
        lemma_grown_ended(h, cfg, ls, run, units, i, c);
    } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
        lemma_grown_cut(h, cfg, ls, run, units, i, j);
    } else {
        lemma_put_shape(old, u, new, w, w2, fs, j);
        lemma_put_grown(h, cfg, ls[j], b, xs);
    }
}

/// ... or was ended by the unit's datagram: the history up to the packet that did marks no path.
#[verifier::spinoff_prover]
proof fn lemma_grown_cut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len() ==> view_grown(h, cfg, ls, run, units, i, j),
        tps_as(led_of(run, units, i).0, ls),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let l = ls[j];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
    let (b, g) = (fs[j], whole_of(run, units, i + 1)[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (e, z, m, m0) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, old.slots[c].addrs);
    let o = e.steps.len() as int;
    assert(g == woven(z, m, false, o, b, xs));
    assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open);
    assert(slot_grown(h, cfg, ls, run, units, i, c) && all_grown(h, cfg, l, b)) by {
        reveal(view_grown);
    }
    lemma_view_tied(h, cfg, run, units, i, c);
    lemma_unit_flights(h, cfg, run, units, i, j);
    assert(flights(h, g) == flights(h, b) + flights(h, xs));
    assert(ld_ok(z) && o <= z.steps.len() && flights(h, xs).len() == 0 && tied(sents(z.steps), flights(h, g), m)) by {
        reveal(starts_at);
    }
    lemma_cut_marks(old, u->Datagram_now, new, c);
    lemma_judged_woven(h, z, m, false, o, b, xs, m);
    lemma_woven_goes(h, z, m, false, o, b, xs, g, false);
    lemma_woven_flights(h, z, m, false, o, b, xs);
    lemma_wholes_upto(h, cfg, run, units, i + 1, i + 1);
    lemma_view_apart(h, cfg, ls, run, units, i + 1, j);
    assert(z.at(o) == e.now_state() && z.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
        assert(o > 0 ==> z.steps.subrange(0, o)[o - 1] == z.steps[o - 1]);
    }
    assert(paths_met(h, cfg, l, b, e.now_state(), m0, true)) by {
        reveal(slot_grown);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i + 1);
    assert(new.slots.contains_key(c));
    assert(crate::slot_paths::addrs_apart(m)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(flights(h, b).is_prefix_of(flights(h, g))) by {
        assert(flights(h, g).take(flights(h, b).len() as int) =~= flights(h, b));
    }
    lemma_paths_widen(h, cfg, l, b, g, e, z, m0, m, true);
    assert forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(z.at(o), path_slot(q)) implies found_on(h, cfg, l, b, xs, m[q], false) by {
        reveal(paths_met);
    }
    lemma_grown_on(h, cfg, l, b, g, xs, z, o, m, false);
}

/// The history up to the packet that ended the connection goes on from the one before, and no step of it marks a path.
#[verifier::spinoff_prover]
proof fn lemma_cut_marks(old: SpecServer, now: u64, new: SpecServer, c: ConnId)
    requires
        cut_there(old, now, new, c),
    ensures
        marks_last(cut_ld(old, now, new, c), old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    let e = old.slots[c].q.h3s.conn.ld;
    let z = cut_ld(old, now, new, c);
    assert(cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
    lemma_ran_unlimited(e, z, new.slots[c].q.log.take(k), old.slots[c].q.log.len(), clamped(now, old.slots[c].q.h3s.conn.now));
    reveal(marks_last);
}

/// What a log's entries do to a history marks no path.
proof fn lemma_ran_unlimited(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        o.steps.len() <= n.steps.len(),
        n.steps.take(o.steps.len() as int) =~= o.steps,
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Limited),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_unlimited(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        lemma_ran_unlimited(o, m, b.drop_last(), i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                lemma_frames_unlimited(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(b.drop_last().take(seen as int)));
            },
            _ => {
                lemma_idle_unlimited(m, n);
            },
        }
        assert(n.steps.take(o.steps.len() as int) =~= o.steps) by {
            assert forall|v: int| 0 <= v < o.steps.len() implies n.steps[v] == o.steps[v] by {
                assert(n.steps.take(m.steps.len() as int)[v] == m.steps[v]);
                assert(m.steps.take(o.steps.len() as int)[v] == o.steps[v]);
            }
        }
        assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Limited) by {
            if v < m.steps.len() {
                assert(n.steps.take(m.steps.len() as int)[v] == m.steps[v]);
            }
        }
    }
}

proof fn lemma_idle_unlimited(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        o.steps.len() <= n.steps.len(),
        n.steps.take(o.steps.len() as int) =~= o.steps,
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Limited),
{
    reveal(ld_idle);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Limited) by {
        assert(no_frames(n.steps[v].act));
    }
}


/// ... which polled while the connection was open.
#[verifier::spinoff_prover]
proof fn lemma_grown_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        slot_grown(h, cfg, ls, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            0 <= j < ls.len() && all_grown(h, cfg, ls[j], whole_of(run, units, i)[j])
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int, run[i].slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    if y.n <= m {
        lemma_put_grown(h, cfg, l, b, xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let (e, r) = (s.q.h3s.conn.ld, y.r);
        let o = e.steps.len() as int;
        let g = woven(r, y.addrs, true, o, b, zs);
        lemma_ends_start(h, cfg, run, units, i, c, y);
        lemma_ending_unmarked(h, cfg, run, units, i, c, k);
        assert(r.at(o) == e.now_state() && o <= r.steps.len() && r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
        assert forall|v: int| o <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Acked) by {
            reveal(polls_on);
        }
        assert(ld_ok(r) && tied(sents(r.steps), flights(h, b) + flights(h, zs), y.addrs)) by {
            reveal(starts_at);
        }
        lemma_woven_flights(h, r, y.addrs, true, o, b, zs);
        lemma_view_tied(h, cfg, run, units, i, c);
        let pred = |a: Act| grows_on(h, g, r, o, y.addrs, true, a);
        lemma_woven_goes(h, r, y.addrs, true, o, b, zs, g, true);
        lemma_judged_woven(h, r, y.addrs, true, o, b, zs, y.addrs);
        lemma_unit_at(h, cfg, run, units, i);
        assert(grows(w.ls, w2.ls)) by {
            reveal(unit_at);
        }
        assert(whole_of(run, units, i + 1)[j] == put_all(g, us));
        lemma_view_apart_ended(h, cfg, ls, run, units, i, c, g, us);
        assert(flights(h, b).is_prefix_of(flights(h, g))) by {
            assert(flights(h, g).take(flights(h, b).len() as int) =~= flights(h, b));
        }
        assert(midst(units, i, c));
        assert(paths_met(h, cfg, l, b, e.now_state(), s.addrs, false)) by {
            reveal(slot_grown);
        }
        // The addresses the history is read by are the slot's.
        assert(y.addrs == s.addrs);
        assert forall|q: PathId| #[trigger] y.addrs.contains_key(q) && lets_on(r.at(o), path_slot(q)) implies found_on(h, cfg, l, b, zs, y.addrs[q], true) by {
            reveal(paths_met);
        }
        lemma_grown_on(h, cfg, l, b, g, zs, r, o, y.addrs, true);
        lemma_put_grown(h, cfg, l, g, us);
    }
}

/// The acts of an ending transmit, before it ended, begin those of the next view.
proof fn lemma_view_apart_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, g: Seq<Act>, us: Seq<Act>)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < ls.len(),
        whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]] == put_all(g, us),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i + 1).0.ls.len(),
    ensures
        apart_all(pkts(h, g)),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let f = put_all(g, us);
    lemma_view_apart(h, cfg, ls, run, units, i + 1, j);
    lemma_puts_may(us, true, false);
    lemma_on_put_all(g, us, |y: Act| may_be(true, false, y));
    assert(g.len() <= f.len() && f.take(g.len() as int) == g) by {
        reveal(goes_on);
    }
    lemma_pkts_cat(h, g, f.skip(g.len() as int));
    assert(g + f.skip(g.len() as int) =~= f);
    assert(pkts(h, f).take(pkts(h, g).len() as int) =~= pkts(h, g));
    lemma_apart_first(pkts(h, g), pkts(h, f));
}

/// The datagrams of a transmit that ended its connection were polls that returned one: they mark nothing.
#[verifier::spinoff_prover]
proof fn lemma_ending_unmarked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 < k <= run[i + 1].hist.len() - run[i].hist.len(),
        crate::rooms::ran(chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, k),
    ensures
        marks_last(chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[k].h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    let now = u->Transmit_now;
    assert(0 <= w.who[c] < w.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        lemma_unit_at(h, cfg, run, units, i);
    }
    crate::ending_home::lemma_ending_chain(h, cfg, run, units, i, c);
    let (chain, paths) = chain_of(old, c, now, new);
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k - 1));
    quictls::hearing::lemma_sent_open(chain[k - 1], now, chain[k], Some(paths[k - 1]), new.hist[old.hist.len() + k - 1]->Sent_bytes);
    assert(chain[k].h3s.conn.v_phase_spec() is Open);
    crate::home_unit::lemma_chain_quiet(old, c, now, new, chain, paths, k, now);
    lemma_unmarked_last(chain[k].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The lives at an earlier view have the transport parameters of the later.
proof fn lemma_tps_back(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        tps_as(led_of(run, units, k + 1).0, ls),
    ensures
        tps_as(led_of(run, units, k).0, ls),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_unit_at(h, cfg, run, units, k);
    assert(grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
        assert(life_grows(w.ls[m], w2.ls[m]));
    }
}

/// A slot at view `i + 1` that leads the life and is open.
proof fn lemma_led_grown(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i + 1).0.who.contains_key(c) && led_of(run, units, i + 1).0.who[c] == j,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= j < led_of(run, units, i).0.ls.len() ==> view_grown(h, cfg, ls, run, units, i, j),
    ensures
        all_grown(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
        slot_grown(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    if led_of(run, units, i).0.who.contains_key(c) {
        lemma_unit_at(h, cfg, run, units, i);
        lemma_same_who(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
        lemma_unit_before(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
        reveal(view_grown);
        lemma_grown_open(h, cfg, ls, run, units, i, c);
    } else {
        lemma_grown_born(h, cfg, ls, run, units, i, c);
    }
}

/// At every view, of every life.
#[verifier::spinoff_prover]
pub proof fn lemma_grown_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        grow_ok(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        view_grown(h, cfg, ls, run, units, k, j),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        assert(w2.ls.len() == 0);
    } else {
        let i = k - 1;
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < led_of(run, units, i).0.ls.len() {
            lemma_grown_upto(h, cfg, ls, run, units, i, j);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies slot_grown(
            h, cfg, ls, run, units, k, c) by {
            lemma_led_grown(h, cfg, ls, run, units, i, j, c);
        }
        if led(w2, j) && run[k].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            lemma_led_grown(h, cfg, ls, run, units, i, j, c);
        } else {
            lemma_grown_shut(h, cfg, ls, run, units, i, j);
        }
        reveal(view_grown);
    }
}

/// `grows_met` of every life's whole acts.
pub proof fn lemma_paths_grows_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int)
    requires
        grow_ok(h, cfg, ls, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
    ensures
        grows_met(h, cfg, ls[j]),
{
    let n = units.len() as int;
    lemma_grown_upto(h, cfg, ls, run, units, n, j);
    assert(all_grown(h, cfg, ls[j], ls[j].acts)) by {
        reveal(view_grown);
    }
    reveal(all_grown);
    reveal(grows_met);
}

} // verus!
