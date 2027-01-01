//! The road step of every unit of a run (`road_upto::road_step`, row mm-rec-paths), from its parts (`road_dgram`, `road_units`,
//! `road_held`, `road_upto`) and, here, a timer that changes the server's path and a datagram or a pump that gives the slot nothing to read. One
//! case is not proved yet (carryover mm-rec-paths) and is asked of the caller (`road_left`): a datagram after which the server is still on a
//! path that the acts have left (`road_late::left_behind`).
use vstd::prelude::*;

use crate::challenged::lemma_leader;
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::heard_step::act_of;
use crate::home_rtt::tps_as;
use crate::home_unit::{acts_as, hears, lemma_pumped_is};
use crate::strip::strip;
use crate::judged_run::unit_at;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::paths_run::{idle_pump, lemma_quiet_facts, lemma_unfed_pump, lemma_was_open};
use crate::road_dgram::{lemma_road_datagram, lemma_road_opens, lemma_unit_facts, lemma_whole_step, takes};
use crate::road_held::{all_hold, holds_active, lemma_born_road, lemma_hold_upto};
use crate::road_units::{
    calm, calms, lemma_road_said, lemma_road_shell, lemma_road_transmit, lemma_said_calm, lemma_said_lives, lemma_view_calm,
    lemma_whole_calm, said_only,
};
use crate::road_upto::{lemma_active_address, lemma_road_observe, lemma_seen_time, road_step, road_upto, road_view};
use crate::roads::{road_facts, lemma_road_facts};
use crate::theorem::*;
use crate::wrote::leader;
use crate::woven::{whole_next, whole_of};
use quic::route::{ConnId, SpecRoute};
use quictls::glue::TlsCall;

verus! {

/// Unit `k` is one that the road step is not proved of (carryover mm-rec-paths), for the connection `c`.
pub open spec fn road_unproved(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    ||| takes(run[k], units[k], c) && hears(run[k], units[k], run[k + 1], c) && path_failed(
        h,
        cfg,
        ls[j],
        whole_of(run, units, k)[j],
        road(run[k], c),
    ) && crate::road_late::left_behind(h, cfg, ls[j], whole_of(run, units, k + 1)[j], road(run[k], c), road(run[k + 1], c))
}

/// The road step of those.
#[verifier::opaque]
pub open spec fn road_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId|
        0 <= k < units.len() && #[trigger] open_one(run, units, k + 1, c) && led_of(run, units, k).0.who.contains_key(c)
            && road_unproved(h, cfg, ls, run, units, k, c) && road_view(h, cfg, ls, run, units, k, c) ==> road_view(h, cfg, ls, run, units, k + 1, c)
}

/// Every unit of a run takes the road of each connection with it.
pub proof fn lemma_road_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        road_left(h, cfg, ls, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        road_step(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, 0),
{
    assert(road_upto(h, cfg, ls, run, units, 0)) by {
        reveal(road_upto);
        assert(led_of(run, units, 0) == led_none());
        assert forall|k: int, c: ConnId| 0 <= k <= 0 && #[trigger] open_one(run, units, k, c) implies road_view(h, cfg, ls, run, units, k, c) by {
            assert(!led_none().0.who.contains_key(c));
        }
    }
    assert forall|m: int| 0 <= m < units.len() && #[trigger] road_upto(h, cfg, ls, run, units, m) implies road_upto(h, cfg, ls, run, units, m + 1) by {
        lemma_road_on(h, cfg, ls, run, units, m);
    }
    reveal(road_step);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_road_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        road_left(h, cfg, ls, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        road_upto(h, cfg, ls, run, units, m),
    ensures
        road_upto(h, cfg, ls, run, units, m + 1),
{
    assert forall|k: int, c: ConnId| 0 <= k <= m + 1 && #[trigger] open_one(run, units, k, c) implies road_view(h, cfg, ls, run, units, k, c) by {
        reveal(road_upto);
        if k == m + 1 {
            if open_one(run, units, m, c) {
                assert(road_view(h, cfg, ls, run, units, m, c));
            }
            lemma_road_next(h, cfg, ls, run, units, m, c);
        }
    }
    reveal(road_upto);
}

/// One unit, one connection.
#[verifier::spinoff_prover]
proof fn lemma_road_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        road_left(h, cfg, ls, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
        open_one(run, units, k, c) ==> road_view(h, cfg, ls, run, units, k, c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    let w = led_of(run, units, k).0;
    if !w.who.contains_key(c) {
        lemma_born_road(h, cfg, ls, run, units, k, c);
        return;
    }
    lemma_stood(h, cfg, run, units, k, c);
    match units[k] {
        Unit::Observe { .. } => lemma_road_observe(h, cfg, ls, run, units, k, c),
        Unit::Transmit { .. } => lemma_road_transmit(h, cfg, ls, run, units, k, c),
        Unit::Slot { .. } | Unit::Part { .. } | Unit::Deferred { .. } | Unit::Dropped { .. } | Unit::Told { .. } => lemma_road_shell(h, cfg, ls, run, units, k, c),
        Unit::Timer { .. } => {
            if road(run[k + 1], c) == road(run[k], c) {
                lemma_road_timer(h, cfg, ls, run, units, k, c);
            } else {
                lemma_holds_on(h, cfg, run, units, k, c);
                assert(run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec())) by {
                    reveal(road_view);
                }
                lemma_road_changed(h, cfg, ls, run, units, k, c);
            }
        },
        Unit::Datagram { .. } | Unit::Pump { .. } => {
            if takes(run[k], units[k], c) && hears(run[k], units[k], run[k + 1], c) {
                let j = w.who[c];
                if path_failed(h, cfg, ls[j], whole_of(run, units, k)[j], road(run[k], c)) {
                    if crate::road_late::left_behind(h, cfg, ls[j], whole_of(run, units, k + 1)[j], road(run[k], c), road(run[k + 1], c)) {
                        assert(road_unproved(h, cfg, ls, run, units, k, c));
                        reveal(road_left);
                    } else {
                        lemma_on_road(h, cfg, ls, run, units, k, c);
                        assert(run[k].slots[c].addrs.contains_key(run[k].slots[c].q.h3s.conn.paths.paths.active_spec())) by {
                            reveal(road_view);
                        }
                        crate::road_late::lemma_road_late(h, cfg, ls, run, units, k, c);
                    }
                } else {
                    lemma_on_road(h, cfg, ls, run, units, k, c);
                    assert(road(run[k], c) == current_path(h, cfg, ls[j], whole_of(run, units, k)[j])) by {
                        reveal(road_view);
                    }
                    lemma_road_datagram(h, cfg, ls, run, units, k, c);
                }
            } else {
                lemma_road_quiet(h, cfg, ls, run, units, k, c);
            }
        },
    }
}

/// A connection that a life led before a unit and that is open after it was open before it, in a slot that holds its path.
#[verifier::spinoff_prover]
proof fn lemma_stood(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        open_one(run, units, k, c),
        run[k].slots.contains_key(c),
        holds_active(run[k].slots[c].q),
        unit_ok(run[k], units[k], run[k + 1]),
        units[k] matches Unit::Transmit { slot, now } ==> sent_ok(run[k], slot, now, run[k + 1]),
        unit_step(run[k], units[k], run[k + 1]),
{
    lemma_unit_facts(h, cfg, run, units, k);
    lemma_leader(run[k], led_of(run, units, k).0, c);
    assert(crate::paths_run::open_led(run, units, k + 1, c));
    lemma_was_open(h, cfg, run, units, k, c);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_hold_upto(h, cfg, run, units, k);
    assert(holds_active(run[k].slots[c].q)) by {
        reveal(all_hold);
    }
    assert(unit_ok(run[k], units[k], run[k + 1])) by {
        reveal(unit_at);
    }
}

/// A timer that changed the server's path: the account says where it went.
#[verifier::spinoff_prover]
proof fn lemma_road_changed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        units[k] is Timer,
        open_one(run, units, k + 1, c),
        on_road(run[k], run[k + 1], c),
        road(run[k + 1], c) != road(run[k], c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_changed_facts(h, cfg, ls, run, units, k, c);
    crate::road_upto::lemma_road_strayed(h, cfg, ls, run, units, k, c);
}

/// What `road_upto::lemma_road_strayed` asks of the view after a unit.
#[verifier::spinoff_prover]
proof fn lemma_changed_facts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
    ensures
        ({
            let (w2, new) = (led_of(run, units, k + 1).0, run[k + 1]);
            let j = w2.who[c];
            let a = whole_of(run, units, k + 1)[j];
            &&& world_ok(new, w2) && w2.who.contains_key(c) && 0 <= j < w2.ls.len()
            &&& new.slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& new.slots[c].addrs.contains_key(new.slots[c].q.h3s.conn.paths.paths.active_spec())
            &&& new.cfg == cfg
            &&& ls[j].tp == new.slots[c].q.tls.tp
            &&& a.len() > 0 && (a.last() is Opened ==> 0 <= a.last()->Opened_at < new.hist.len())
            &&& new.hist.is_prefix_of(h)
        }),
{
    hide(server_ok_run);
    lemma_holds_on(h, cfg, run, units, k, c);
    lemma_slot_tp(h, cfg, ls, run, units, k + 1, c);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k + 1);
    lemma_seen_time(h, cfg, run, units, k + 1, c);
    assert(run[k + 1].hist.is_prefix_of(h)) by {
        crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    }
    lemma_last_within(h, cfg, run, units, k + 1, c);
}

/// The transport parameters of an open slot are those of the life it leads.
#[verifier::spinoff_prover]
proof fn lemma_slot_tp(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= k <= units.len(),
        open_one(run, units, k, c),
        run_ok(h, cfg, run, units),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].q.tls.tp == ls[led_of(run, units, k).0.who[c]].tp,
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::paths_run::lemma_tps_upto(h, cfg, ls, run, units, k);
    crate::challenged::lemma_leader(s, w, c);
    let j = w.who[c];
    assert(ls[j].tp == w.ls[j].tp);
    assert(crate::heard_step::slot_told(s.hist, s.cfg, w.ls[j], s.slots[c].q)) by {
        reveal(crate::heard_step::heard_ok);
    }
}

/// A packet that ends the whole acts of a connection is in its view's history.
#[verifier::spinoff_prover]
proof fn lemma_last_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        world_ok(run[k], led_of(run, units, k).0),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            a.len() > 0 && a.last() is Opened ==> 0 <= a.last()->Opened_at < run[k].hist.len()
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (a, m) = (whole_of(run, units, k)[j], w.ls[j].acts);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(m)) by {
        reveal(crate::woven::wholes);
    }
    if a.len() > 0 && a.last() is Opened {
        let v = crate::gone_tls::lemma_strip_has(a, a.len() - 1);
        let i = crate::gone_tls::lemma_strip_from(m, v);
        let at = a.last()->Opened_at;
        assert(crate::strip::blank(m[i]) == crate::strip::blank(a.last()));
        assert(crate::master::takes(m[i], at));
        crate::recs::lemma_owned_in(run[k], w, j);
        assert(crate::recs::acts_in(run[k].hist, m));
    }
}

/// A timer that left the server's path.
#[verifier::spinoff_prover]
proof fn lemma_road_timer(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Timer,
        open_one(run, units, k + 1, c),
        run[k].slots.contains_key(c),
        road_view(h, cfg, ls, run, units, k, c),
        road(run[k + 1], c) == road(run[k], c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_holds_on(h, cfg, run, units, k, c);
    assert(said_only(units[k])) by {
        reveal(said_only);
    }
    lemma_road_said(h, cfg, ls, run, units, k, c);
}

/// The server has an address for the path of an open connection after a unit.
#[verifier::spinoff_prover]
proof fn lemma_holds_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k + 1, c),
    ensures
        run[k + 1].slots.contains_key(c),
        run[k + 1].slots[c].addrs.contains_key(run[k + 1].slots[c].q.h3s.conn.paths.paths.active_spec()),
{
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_unit_facts(h, cfg, run, units, k);
    lemma_leader(run[k + 1], led_of(run, units, k + 1).0, c);
    lemma_hold_upto(h, cfg, run, units, k + 1);
    assert(holds_active(run[k + 1].slots[c].q)) by {
        reveal(all_hold);
    }
    lemma_active_address(h, cfg, run, units, k + 1, c);
}

/// What `lemma_road_datagram` asks of the view before.
#[verifier::spinoff_prover]
proof fn lemma_on_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        open_one(run, units, k, c),
    ensures
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]].len() > 0,
{
    lemma_seen_time(h, cfg, run, units, k, c);
}

/// A datagram or a pump that gives the slot nothing to read appends calm acts.
#[verifier::spinoff_prover]
proof fn lemma_quiet_xs(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, got: Seq<Fr>, x: Addr)
    requires
        u is Datagram || u is Pump,
        !hears(old, u, new, c) || idle_pump(old, u, c),
        unit_ok(old, u, new),
        world_ok(old, w),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            forall|i: int| 0 <= i < xs.len() ==> calm(h, got, #[trigger] xs[i], x)
        }),
{
    let j = w.who[c];
    let m = moved_next(old, u, new, w);
    let g = said_next(old, u, new, m);
    assert(acts_next(old, u, new, w) == g) by {
        reveal(acts_next);
    }
    lemma_leader(old, w, c);
    let ys = lemma_quiet_moved(old, u, new, w, c);
    assert(g.who == m.who);
    assert(led(m, j));
    assert(leader(m, j) == c) by {
        let e = leader(m, j);
        assert(m.who.contains_key(e) && m.who[e] == j);
    }
    let at = taken_up(old, u, new);
    let ss = said_acts(conn_in(old, c), new.slots[c].q, m.ls[j].acts, at);
    assert(g.ls[j].acts == m.ls[j].acts + ss);
    assert(w2.ls[j].acts == g.ls[j].acts);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs =~= ys + ss);
    lemma_said_calm(h, got, conn_in(old, c), new.slots[c].q, m.ls[j].acts, at, x);
    assert forall|i: int| 0 <= i < xs.len() implies calm(h, got, #[trigger] xs[i], x) by {
        if i < ys.len() {
            assert(xs[i] == ys[i] && ys[i] is Tls);
        } else {
            assert(xs[i] == ss[i - ys.len()]);
        }
    }
}

/// What such a unit does to the life of `c` before HTTP/3 reads: nothing, or what TLS is fed.
#[verifier::spinoff_prover]
proof fn lemma_quiet_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId) -> (ys: Seq<Act>)
    requires
        u is Datagram || u is Pump,
        !hears(old, u, new, c) || idle_pump(old, u, c),
        unit_ok(old, u, new),
        world_ok(old, w),
        w.who.contains_key(c),
        moved_next(old, u, new, w).who.contains_key(c) && moved_next(old, u, new, w).who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (m, j) = (moved_next(old, u, new, w), w.who[c]);
            &&& j < m.ls.len()
            &&& m.ls[j].acts == w.ls[j].acts + ys
            &&& forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Tls
            &&& forall|e: ConnId| #[trigger] m.who.contains_key(e) && m.who[e] == j ==> e == c
        }),
{
    reveal(moved_next);
    reveal(hears);
    let j = w.who[c];
    let m = moved_next(old, u, new, w);
    lemma_leader(old, w, c);
    let mut ys = Seq::<Act>::empty();
    assert(w.ls[j].acts + ys =~= w.ls[j].acts);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(m == dgram_next(old, u, new, w));
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) if old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new) => {
                    lemma_leader_other(old, w, c, e);
                },
                _ => {},
            }
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            assert(m == heard_next(old, new, w, e, stash_ix(old.hist, w.owner, w.who[e], old.slots[e]), draw_ix(old.hist)));
            if e != c {
                lemma_leader_other(old, w, c, e);
            } else {
                let (a, b) = (old.slots[c].q, new.slots[c].q);
                lemma_unfed_pump(a, now, rnd, b, ev, prog);
                ys = heard_more(w.ls[j], a.log, b.log, stash_ix(old.hist, w.owner, j, old.slots[c]), draw_ix(old.hist));
                lemma_unfed_tls(b.log, a.log.len() as int, b.log.len() as int, stash_ix(old.hist, w.owner, j, old.slots[c]), draw_ix(old.hist), w.ls[j].acts.len());
            }
        },
        _ => {},
    }
    ys
}

/// Another slot's life is another life.
proof fn lemma_leader_other(s: SpecServer, w: World, c: ConnId, e: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c),
        s.slots.contains_key(e),
        e != c,
    ensures
        w.who.contains_key(e),
        w.who[e] != w.who[c],
{
    assert(w.who.dom().contains(e));
}

/// A log that took no packet since `n` makes acts of TLS alone.
proof fn lemma_unfed_tls(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n <= k <= log.len(),
        forall|v: int| n <= v < k ==> !((#[trigger] log[v]) is Got) && !(log[v] is Bad),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> (#[trigger] log_acts(log, n, k, at, r, m)[v]) is Tls,
    decreases k,
{
    if k > n {
        lemma_unfed_tls(log, n, k - 1, at, r, m);
        assert(!(log[k - 1] is Got) && !(log[k - 1] is Bad));
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|v: int| 0 <= v < ys.len() implies (#[trigger] ys[v]) is Tls by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                assert(ys[v] == act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m)));
            }
        }
    }
}

/// The road step, of a datagram or a pump that gives the slot nothing to read.
#[verifier::spinoff_prover]
proof fn lemma_road_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Pump,
        !(takes(run[k], units[k], c) && hears(run[k], units[k], run[k + 1], c)),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        holds_active(run[k].slots[c].q),
        open_one(run, units, k + 1, c),
        road_view(h, cfg, ls, run, units, k, c),
    ensures
        road_view(h, cfg, ls, run, units, k + 1, c),
{
    lemma_quiet_calms(h, cfg, run, units, k, c);
    lemma_quiet_path(h, cfg, run, units, k, c);
    lemma_holds_on(h, cfg, run, units, k, c);
    lemma_view_calm(h, cfg, ls, run, units, k, c, led_of(run, units, k).0.who[c]);
}

/// Its whole acts grew by calm ones.
#[verifier::spinoff_prover]
proof fn lemma_quiet_calms(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Pump,
        !hears(run[k], units[k], run[k + 1], c) || idle_pump(run[k], units[k], c),
        run[k].slots.contains_key(c),
        open_one(run, units, k + 1, c),
    ensures
        open_one(run, units, k, c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        ({
            let j = led_of(run, units, k).0.who[c];
            let b = whole_of(run, units, k)[j];
            &&& b.len() > 0
            &&& calms(h, frames_in(h, b), b, whole_of(run, units, k + 1)[j], road(run[k], c))
        }),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_said_lives(h, cfg, run, units, k, c);
    lemma_seen_time(h, cfg, run, units, k, c);
    lemma_unit_facts(h, cfg, run, units, k);
    let j = w.who[c];
    let b = whole_of(run, units, k)[j];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_quiet_xs(h, old, u, new, w, w2, c, frames_in(h, b), road(old, c));
    lemma_whole_calm(h, old, u, new, c, b, xs, road(old, c));
}

/// And the server's path stayed.
#[verifier::spinoff_prover]
proof fn lemma_quiet_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Pump,
        !hears(run[k], units[k], run[k + 1], c) || idle_pump(run[k], units[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        holds_active(run[k].slots[c].q),
        open_one(run, units, k + 1, c),
    ensures
        road(run[k + 1], c) == road(run[k], c),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(crate::paths_run::open_led(run, units, k + 1, c));
    let xs = lemma_quiet_facts(h, cfg, run, units, k, c);
    lemma_unit_facts(h, cfg, run, units, k);
    lemma_leader(new, led_of(run, units, k + 1).0, c);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    if !hears(old, u, new, c) {
        lemma_unheard_paths(old, u, new, c);
    } else {
        let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
        let fs = whole_of(run, units, k);
        let gs = whole_next(old, u, new, w, w2, fs);
        lemma_whole_step(run, units, k);
        lemma_quiet_calms(h, cfg, run, units, k, c);
        lemma_active_address(h, cfg, run, units, k, c);
        let n = fs[w.who[c]].len() as int;
        assert(gs[w2.who[c]].take(n) =~= fs[w.who[c]]);
        lemma_road_opens(h, cfg, old, u, new, w, w2, fs, gs, c, n);
        assert forall|i: int| n <= i < gs[w2.who[c]].len() implies !((#[trigger] gs[w2.who[c]][i]) is Opened) by {
            assert(calm(h, frames_in(h, fs[w.who[c]]), gs[w2.who[c]][i], road(old, c)));
        }
    }
}

/// A datagram or a pump that is none of the slot's own leaves its paths.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unheard_paths(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram || u is Pump,
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c].q.h3s.conn.paths.paths == old.slots[c].q.h3s.conn.paths.paths,
{
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            if new.slots != old.slots {
                match shell_route(old, d, from) {
                    SpecRoute::Reset(e) if e == c => {
                        let tail = d.subrange(d.len() - 16, d.len() as int);
                        let ev = choose|ev: Seq<quic::h3s_event::AppEvent>| #[trigger] quictls::api::qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
                        quictls::qsg::feds::lemma_feds_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
                    },
                    SpecRoute::NewInitial => {
                        assert(initial_ok(old, d, from, now, rnd, new));
                        assert(new.slots[c] == old.slots[c]);
                    },
                    _ => {
                        assert(new.slots[c] == old.slots[c]);
                    },
                }
            }
        },
        _ => {
            lemma_pumped_is(old, u, new);
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

} // verus!
