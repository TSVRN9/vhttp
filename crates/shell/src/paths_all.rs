//! `view_all` of every open slot at every view of every run (row mm-rec-paths, docs/areas/cl-recpaths.md), by induction over the units:
//! the round trip of each path, and in each space in use the largest number named and in flight what no act decided. A unit that hears no
//! datagram keeps it (`paths_quiet`), its window as `paths_q_quiet::lemma_quiet_win` says. A delivered datagram keeps it (`paths_carry`), of
//! its packets `dg_held`. A connection's first unit leaves it so (`paths_born`). The other units that hear one are a premise
//! (`open_carried`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged};
use crate::exact::*;
use crate::fits_run::lemma_open_any;
use crate::home_ack::apart_all;
use crate::home_rtt::{lemma_cfg_upto, lemma_seen_at, tps_as};
use crate::home_unit::hears;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_born::lemma_born_carried_at;
use crate::paths_carry::*;
#[cfg(verus_keep_ghost)]
use crate::paths_q_quiet::{lemma_born_queue, lemma_quiet_win, queue_at};
use crate::paths_fated::*;
use crate::paths_heard::*;
use crate::paths_packet::*;
use crate::paths_quiet::*;
use crate::paths_run::*;
use crate::paths_unit::roads_kept;
use crate::paths_valid::answers_kept;
use crate::paths_win::win_all;
use crate::recs::{flights, tied};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// Unit `i` gives the slot `c` no datagram to read: not one delivered to it, and no pump of one it keeps.
pub open spec fn quiet_unit(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    !hears(run[i], units[i], run[i + 1], c) || idle_pump(run[i], units[i], c)
}

/// Each path's window at view `k` is the one the acts have to its address (`paths_win::win_all`, `paths_home::same_cwnd`).
#[verifier::opaque]
pub open spec fn win_at(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    win_all(h, whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// Of each delivered datagram: no answer to a challenge was lost before it (`paths_valid::answers_kept`), and of its packets the road
/// hypothesis (RFC 9002 §6.1.2, row mm-path-act) and no answer lost at a frame (`paths_unit::roads_kept`, row mm-past-full).
#[verifier::opaque]
pub open spec fn dg_held(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) ==> answers_kept(h, run, units, i, c) && roads_kept(#[trigger] dg_of(cfg, ls, run, units, h, i, c))
}

/// A unit that hears a datagram otherwise (a pump of the one kept, a datagram on a new path that did not move the connection) keeps `carried`, and the controller's
/// queue the acts' (`paths_q_quiet::queue_at`).
#[verifier::opaque]
pub open spec fn open_carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && !quiet_unit(run, units, i, c)
            && !dg_case(run, units, i, c) && carried(h, cfg, ls, run, units, i, c) ==> #[trigger] carried(h, cfg, ls, run, units, i + 1, c) && (queue_at(
            h, run, units, i, c) ==> queue_at(h, run, units, i + 1, c))
}

/// Of each delivered datagram before unit `n` on a new path: its life's acts so far count no persistent congestion that did not last
/// (`paths_heard::lasting_new`). The run gives it from the view before the unit (`paths_lasts`), so it is no part of `dg_held`.
pub open spec fn news_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < n && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) ==> #[trigger] lasting_new(h, cfg, ls, run, units, i, c)
}

pub proof fn lemma_news(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lasting_views(h, cfg, ls, run, units),
    ensures
        news_lasting(h, cfg, ls, run, units, n),
{
    hide(server_ok_run);
    assert forall|i: int, c: ConnId|
        0 <= i < n && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) implies #[trigger] lasting_new(h, cfg, ls, run, units, i, c) by {
        crate::paths_run::lemma_was_open(h, cfg, run, units, i, c);
        reveal(lasting_views);
    }
}

/// `dg_held` of the units before `n` only, and `news_lasting`.
#[verifier::opaque]
pub open spec fn dg_held_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < n && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) ==> answers_kept(h, run, units, i, c) && roads_kept(#[trigger] dg_of(cfg, ls, run, units, h, i, c))
            && lasting_new(h, cfg, ls, run, units, i, c)
}

/// `open_carried` of the units before `n` only.
#[verifier::opaque]
pub open spec fn open_carried_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < n && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && !quiet_unit(run, units, i, c)
            && !dg_case(run, units, i, c) && carried(h, cfg, ls, run, units, i, c) ==> #[trigger] carried(h, cfg, ls, run, units, i + 1, c) && (queue_at(
            h, run, units, i, c) ==> queue_at(h, run, units, i + 1, c))
}

/// The premises of a whole run are those of its units before any `n`.
pub proof fn lemma_held_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, n: int)
    ensures
        dg_held(h, cfg, ls, run, units) && news_lasting(h, cfg, ls, run, units, n) ==> dg_held_upto(h, cfg, ls, run, units, n),
        open_carried(h, cfg, ls, run, units) ==> open_carried_upto(h, cfg, ls, run, units, n),
{
    reveal(dg_held);
    reveal(dg_held_upto);
    reveal(open_carried);
    reveal(open_carried_upto);
}

/// The round trips of every open slot at every view up to `m` (RFC 9002 §5), from what the units before `m` are held to: nothing
/// of a later unit.
#[verifier::spinoff_prover]
pub proof fn lemma_rtt_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        tps_as(led_of(run, units, m).0, ls),
        dg_held_upto(h, cfg, ls, run, units, m),
        open_carried_upto(h, cfg, ls, run, units, m),
    ensures
        forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_led(run, units, k, c) ==> rtt_view(h, cfg, ls, run, units, k, c),
{
    hide(server_ok_run);
    assert forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_led(run, units, k, c) implies rtt_view(h, cfg, ls, run, units, k, c) by {
        crate::resting::lemma_tps_back(h, cfg, run, units, ls, k, m);
        lemma_upto_less(h, cfg, ls, run, units, k, m);
        lemma_carried_upto(h, cfg, ls, run, units, k, c);
        crate::paths_rtt::lemma_apart_at(h, cfg, run, units, k, c);
        lemma_carried_rtt(h, cfg, ls, run, units, k, c);
    }
}

/// What holds of the units before `n` holds of those before an earlier view.
pub proof fn lemma_upto_less(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int)
    requires
        k <= n,
    ensures
        dg_held_upto(h, cfg, ls, run, units, n) ==> dg_held_upto(h, cfg, ls, run, units, k),
        open_carried_upto(h, cfg, ls, run, units, n) ==> open_carried_upto(h, cfg, ls, run, units, k),
{
    reveal(dg_held_upto);
    reveal(open_carried_upto);
}

/// `rtt_view` is the round trips of `carried`.
#[verifier::spinoff_prover]
pub proof fn lemma_carried_rtt(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        carried(h, cfg, ls, run, units, k, c),
        crate::slot_paths::addrs_apart(run[k].slots[c].addrs),
    ensures
        rtt_view(h, cfg, ls, run, units, k, c),
{
    let j = led_of(run, units, k).0.who[c];
    let (a, s, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs);
    assert(rtt_all(h, cfg, ls[j], a, s, m)) by {
        reveal(carried);
    }
    assert(rtt_told(h, cfg, ls[j], a, s, m)) by {
        reveal(rtt_told);
        assert forall|q: PathId| #[trigger] m.contains_key(q) implies s.v.rtt.contains_key(path_slot(q)) && s.v.cc.contains_key(path_slot(q))
            && s.v.rtt[path_slot(q)] == rtt(h, cfg, ls[j], a, m[q]) by {
            assert(q < 16u64);
            assert(q % 16u64 == q) by (bit_vector)
                requires
                    q < 16u64,
            ;
        }
    }
    reveal(rtt_view);
}

/// No two packets of a space that a life's acts at a view sent have one number.
#[verifier::spinoff_prover]
pub proof fn lemma_apart_at_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 < k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        apart_all(pkts(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])),
{
    hide(server_ok_run);
    let (s, w, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    assert(world_ok(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(0 <= j < w.ls.len()) by {
        reveal(world_ok);
    }
    lemma_acts_say(h, cfg, w.ls[j], s, w, fs, c);
}

/// The two views' ledgers, and what the unit's steps and acts are to them.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_start(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (t: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        quiet_unit(run, units, i, c),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c) && led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
        ({
            let j = led_of(run, units, i).0.who[c];
            let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            &&& quiet_from(h, b, t, r, e.steps.len() as int, m)
            &&& r.at(e.steps.len() as int) == e.now_state()
            &&& whole_of(run, units, i + 1)[j] == strayed(run[i], units[i], run[i + 1], c, b + t)
            &&& woven(r, m, units[i] is Transmit, e.steps.len() as int, b, led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int)) == b + t
        }),
{
    hide(server_ok_run);
    let xs = lemma_quiet_facts(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let b = whole_of(run, units, i)[j];
    let o = e.steps.len() as int;
    let tx = units[i] is Transmit;
    assert(led_of(run, units, i + 1).0.who.contains_key(c));
    lemma_open_any(h, cfg, run, units, i, c);
    assert(r.grew(e));
    assert(starts_at(h, r, tx, o, b, xs, m) && crate::slot_paths::addrs_apart(m) && r.at(o) == e.now_state() && (forall|v: int|
        0 <= v < xs.len() ==> flat(#[trigger] xs[v])) && (forall|v: int| o <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act))) by {
        reveal(quiet_at);
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let a2 = whole_of(run, units, i + 1)[j];
    assert(a2 == strayed(run[i], units[i], run[i + 1], c, woven(r, m, tx, o, b, xs)));
    lemma_strayed_same(h, cfg, arbitrary(), run[i], units[i], run[i + 1], c, woven(r, m, tx, o, b, xs));
    lemma_woven_tail(h, r, m, tx, o, b, xs);
    let t = choose|t: Seq<Act>| #[trigger] still_shut(t) && woven(r, m, tx, o, b, xs) == b + t;
    lemma_ledger_at(h, cfg, run, units, i, c);
    lemma_ledger_at(h, cfg, run, units, i + 1, c);
    lemma_apart_at_view(h, cfg, run, units, i + 1, c);
    lemma_from_make(h, b, t, e, r, m);
    t
}

#[verifier::spinoff_prover]
proof fn lemma_from_make(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, e: LdRun, r: LdRun, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        r.grew(e),
        r.at(e.steps.len() as int) == e.now_state(),
        crate::slot_paths::addrs_apart(m),
        forall|v: int| e.steps.len() <= v < r.steps.len() ==> mild((#[trigger] r.steps[v]).act),
        still_shut(t),
        ledger(h, b, e, e.steps.len() as int, m),
        ledger(h, b + t, r, r.steps.len() as int, m),
        apart_all(pkts(h, b + t)),
    ensures
        quiet_from(h, b, t, r, e.steps.len() as int, m),
{
    let o = e.steps.len() as int;
    assert(r.steps.take(o) =~= e.steps && o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(e.steps.take(o) =~= e.steps);
    assert(sents(e.steps).len() == flights(h, b).len()) by {
        reveal(tied);
    }
}

/// A unit that hears no datagram keeps `carried`, its window as `win_at` says.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        quiet_unit(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        win_at(h, run, units, i + 1, c),
    ensures
        carried(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let t = lemma_quiet_start(h, cfg, run, units, i, c);
    lemma_carried_rtt(h, cfg, ls, run, units, i, c);
    lemma_quiet_view(h, cfg, ls, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let b = whole_of(run, units, i)[j];
    let a = b + t;
    let s = r.now_state();
    lemma_strayed_same(h, cfg, ls[j], run[i], units[i], run[i + 1], c, a);
    assert(view_all(h, cfg, ls[j], b, e.now_state(), m)) by {
        reveal(carried);
    }
    assert(win_all(h, a, s, m)) by {
        reveal(win_at);
    }
    let w = strayed(run[i], units[i], run[i + 1], c, a);
    assert(rtt_told(h, cfg, ls[j], w, s, m)) by {
        reveal(rtt_view);
    }
    assert(rtt_told(h, cfg, ls[j], a, s, m)) by {
        reveal(rtt_told);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(path_slot(p)) && s.v.cc.contains_key(path_slot(p))
            && s.v.rtt[path_slot(p)] == rtt(h, cfg, ls[j], a, m[p]) by {
            assert(rtt(h, cfg, ls[j], w, m[p]) == rtt(h, cfg, ls[j], a, m[p]));
        }
    }
    assert(rtt_all(h, cfg, ls[j], a, s, m)) by {
        reveal(rtt_told);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, ls[j], a, m[p]) by {
            assert(p < 16u64);
            assert(p % 16u64 == p) by (bit_vector)
                requires
                    p < 16u64,
            ;
            assert(path_slot(p) == p);
            assert(rtt(h, cfg, ls[j], strayed(run[i], units[i], run[i + 1], c, a), m[p]) == rtt(h, cfg, ls[j], a, m[p]));
        }
    }
    lemma_quiet_spaces(h, cfg, ls[j], b, t, r, e.steps.len() as int, m);
    assert(view_all(h, cfg, ls[j], a, s, m));
    lemma_strayed_views(h, cfg, ls[j], run[i], units[i], run[i + 1], c, a, s, m);
    lemma_carried_make(h, cfg, ls, run, units, i + 1, c);
}

#[verifier::spinoff_prover]
proof fn lemma_carried_make(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        ({
            let j = led_of(run, units, k).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
        }),
    ensures
        carried(h, cfg, ls, run, units, k, c),
{
    reveal(carried);
}

/// Every space in use after the unit, from those before it.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_spaces(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>)
    requires
        quiet_from(h, b, t, r, o, m),
        view_all(h, cfg, l, b, r.at(o), m),
    ensures
        forall|k: PacketKind| r.now_state().v.space_gen[#[trigger] sp(k)] == 0 ==> space_tab(h, b + t, k, r.now_state(), m),
{
    lemma_since(r, o, r.steps.len() as int);
    assert forall|k: PacketKind| r.now_state().v.space_gen[#[trigger] sp(k)] == 0 implies space_tab(h, b + t, k, r.now_state(), m) by {
        lemma_quiet_space(h, b, t, r, o, m, k);
    }
}

/// Unit `i`, of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_carried_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        dg_held_upto(h, cfg, ls, run, units, i + 1),
        open_carried_upto(h, cfg, ls, run, units, i + 1),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
    ensures
        carried(h, cfg, ls, run, units, i + 1, c),
        queue_at(h, run, units, i + 1, c),
{
    hide(server_ok_run);
    reveal(dg_held_upto);
    reveal(open_carried_upto);
    if quiet_unit(run, units, i, c) {
        lemma_quiet_win(h, cfg, ls, run, units, i, c);
        lemma_quiet_carried(h, cfg, ls, run, units, i, c);
    } else if dg_case(run, units, i, c) {
        let g = dg_of(cfg, ls, run, units, h, i, c);
        assert(answers_kept(h, run, units, i, c) && roads_kept(g) && lasting_new(h, cfg, ls, run, units, i, c));
        lemma_was_open(h, cfg, run, units, i, c);
        assert(view_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld.now_state(),
            run[i].slots[c].addrs)) by {
            reveal(carried);
        }
        assert(pg_queue(h, run, units, i, c)) by {
            reveal(queue_at);
        }
        lemma_dg_held(h, cfg, ls, run, units, i, c);
        lemma_dg_whole(h, cfg, ls, run, units, i, c);
        lemma_dg_queue_next(h, cfg, ls, run, units, i, c);
    }
}

/// A delivered datagram keeps the queue the acts' (`paths_carry::lemma_dg_queue`): what flies before it is of the acts too.
#[verifier::spinoff_prover]
proof fn lemma_dg_queue_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        lasting_new(h, cfg, ls, run, units, i, c),
        dg_case(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        dg_of(cfg, ls, run, units, h, i, c).all_held(),
        queue_at(h, run, units, i, c),
    ensures
        queue_at(h, run, units, i + 1, c),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (a, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
    assert(view_all(h, cfg, ls[j], a, e.now_state(), m)) by {
        reveal(carried);
    }
    assert(0 < i) by {
        if i == 0 {
            assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
        }
    }
    assert(pg_queue(h, run, units, i, c)) by {
        reveal(queue_at);
    }
    lemma_dg_of(h, cfg, ls, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_slot_apart(h, cfg, run, units, i, c);
    lemma_apart_at_view(h, cfg, run, units, i, c);
    lemma_ledger_at(h, cfg, run, units, i, c);
    lemma_flying_view(h, cfg, ls[j], a, e, m);
    assert(queued_at(h, run, units, i, c)) by {
        reveal(queue_at);
        reveal(queued_at);
    }
    lemma_dg_queue(h, cfg, ls, run, units, i, c);
    assert(queue_at(h, run, units, i + 1, c)) by {
        reveal(queue_at);
        reveal(queued_at);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_carried_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        dg_held_upto(h, cfg, ls, run, units, k),
        open_carried_upto(h, cfg, ls, run, units, k),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        open_led(run, units, k, c),
    ensures
        carried(h, cfg, ls, run, units, k, c),
        queue_at(h, run, units, k, c),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let i = k - 1;
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_was_open(h, cfg, run, units, i, c);
            crate::fits_run::lemma_tps_back(h, cfg, ls, run, units, i);
            lemma_upto_less(h, cfg, ls, run, units, i, k);
            lemma_carried_upto(h, cfg, ls, run, units, i, c);
            lemma_carried_next(h, cfg, ls, run, units, i, c);
        } else {
            lemma_born_carried_at(h, cfg, ls, run, units, i, c);
            lemma_born_queue(h, cfg, run, units, i, c);
        }
    }
}

/// Every open slot at every view of every run has `view_all`, and the controller's queue is the acts' (RFC 9002 §5, §6, §7, B.2).
/// Premises: `dg_held`, `open_carried`, `lasting_views`.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        lasting_views(h, cfg, ls, run, units),
    ensures
        forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) ==> carried(h, cfg, ls, run, units, k, c) && queue_at(h, run,
            units, k, c),
{
    hide(server_ok_run);
    assert forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) implies carried(h, cfg, ls, run, units, k, c)
        && queue_at(h, run, units, k, c) by {
        lemma_tps_upto(h, cfg, ls, run, units, k);
        lemma_news(h, cfg, ls, run, units, k);
        lemma_held_upto(h, cfg, ls, run, units, k);
        lemma_carried_upto(h, cfg, ls, run, units, k, c);
    }
}

} // verus!
