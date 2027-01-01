//! The one induction over the run that gives `chal_run::sends_settled` and `rtts_step::dg_left` (row mm-late-answer, mm-rec-paths):
//! at every view, the path an open connection is on is one the acts hold failed only if its validation's time is over
//! (`due_at`), beside the road (`road_upto`), the round trips, the challenges and their live sends (`chals_upto`, `lives_upto`)
//! and the waits of the challenges (`waits_at`). A unit that works for a connection has served its timers first
//! (`wake::worked_run`), so at it the path has not failed: a transmit is from a settled view (`sends_settled_at`), and of a
//! datagram nothing stays open (`dg_left_at`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::acts_of;
use crate::chal_live_run::{lives_at, lives_upto};
use crate::chal_run::{chals_upto, sends_settled, sends_settled_at};
use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::met_waits_table::waits_table;
use crate::paths_heard::{dg_case, dg_of, heard_case, new_case};
use crate::paths_pumped::pg_case;
use crate::pathed::road;
use crate::road_dgram::takes;
use crate::road_upto::*;
use crate::rtts_step::{dg_left, dg_left_at, entry_left};
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::path::expired;

verus! {

/// At view `k` the path that connection `c` is on is one the acts hold failed only if its validation's time is over.
#[verifier::opaque]
pub open spec fn due_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let ps = run[k].slots[c].q.h3s.conn.paths.paths;
    path_failed(h, cfg, ls[j], whole_of(run, units, k)[j], road(run[k], c)) ==> expired(ps.path(ps.active_spec()), run[k].last_now)
}

/// ... and each of its paths has the waits of its challenges at their places among the acts.
#[verifier::opaque]
pub open spec fn waits_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    waits_table(h, cfg, ls[led_of(run, units, k).0.who[c]], acts_of(run, units, k, c, k), run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs)
}

/// The two at every view up to `m` of every open connection.
#[verifier::opaque]
pub open spec fn path_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) ==> due_at(h, cfg, ls, run, units, k, c)
        && waits_at(h, cfg, ls, run, units, k, c)
}

/// The conjoined invariant, up to view `m`.
pub open spec fn joined_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    &&& road_upto(h, cfg, ls, run, units, m)
    &&& rtts_upto(h, cfg, ls, run, units, m)
    &&& chals_upto(h, cfg, ls, run, units, m)
    &&& lives_upto(h, cfg, ls, run, units, m)
    &&& path_upto(h, cfg, ls, run, units, m)
}

/// A connection whose timers were served has no path left whose validation's time is over.
pub(crate) proof fn lemma_later_unexpired(q: quictls::api_spec::qs_view::SpecQuicServer, now: u64)
    requires
        trs_lawful(q.h3s.conn),
        q.v_conn_spec().v_phase_spec() is Open,
        q.v_conn_spec().v_timers_later(now),
    ensures
        crate::served_paths::paths_served(q, now),
{
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_later(q.v_conn_spec(), now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(q.v_conn_spec());
}

/// The unit works for connection `c`: its transmit, or a datagram of its own, delivered or from the backlog.
pub open spec fn works_for(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    (units[i] matches Unit::Transmit { slot, .. } && slot == c) || dg_case(run, units, i, c) && run[i + 1].slots[c] != run[i].slots[c]
}

/// A transmit's unit says so of the view it begins at.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
    ensures
        crate::served_paths::paths_served(run[i].slots[c].q, run[i].last_now),
{
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    crate::gone::lemma_unit_of(h, cfg, run, units, i);
    assert(crate::wake::worked_run(run[i], units[i], run[i + 1])) by {
        reveal(server_ok_run);
    }
    assert(units[i]->Transmit_now == run[i].last_now);
    reveal(crate::wake::sent_run);
}

/// ... and a datagram's unit, delivered or from the backlog, has the connection's timers served.
#[verifier::spinoff_prover]
proof fn lemma_dg_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        dg_case(run, units, i, c),
        run[i + 1].slots[c] != run[i].slots[c],
    ensures
        crate::wake::timers_run(run[i], c, run[i].last_now),
{
    if units[i] is Datagram {
        assert(crate::home_unit::hears(run[i], units[i], run[i + 1], c));
        assert(quic::api_spec::conn_api::route_spec(run[i].route, units[i]->Datagram_d) == quic::route::SpecRoute::Existing(c)) by {
            reveal(crate::home_unit::hears);
        }
        crate::chal_still::lemma_served_datagram(h, cfg, run, units, i, c, units[i]->Datagram_d, units[i]->Datagram_from, units[i]->Datagram_now,
            units[i]->Datagram_rnd);
    } else {
        assert(pg_case(run, units, i, c));
        crate::chal_still::lemma_served_pump(h, cfg, run, units, i, c);
    }
}

/// So of a unit that works for the connection, the paths are served at the view it begins at.
#[verifier::spinoff_prover]
proof fn lemma_works_served(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        open_one(run, units, i, c),
        run[i].slots.contains_key(c),
        lives_at(h, cfg, ls, run, units, i, c),
        works_for(run, units, i, c),
    ensures
        crate::served_paths::paths_served(run[i].slots[c].q, run[i].last_now),
{
    hide(server_ok_run);
    if units[i] matches Unit::Transmit { slot, .. } && slot == c {
        lemma_sent_served(h, cfg, run, units, i, c);
    } else {
        assert(trs_lawful(run[i].slots[c].q.h3s.conn)) by {
            reveal(lives_at);
        }
        lemma_dg_served(h, cfg, run, units, i, c);
        crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
        lemma_later_unexpired(run[i].slots[c].q, run[i].last_now);
    }
}

/// At a unit that works for the connection its path has not failed, and it is on the path the acts are on.
#[verifier::spinoff_prover]
proof fn lemma_works_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        open_one(run, units, i, c),
        works_for(run, units, i, c),
        lives_upto(h, cfg, ls, run, units, i),
        path_upto(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, i),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let a = whole_of(run, units, i)[j];
            &&& road(run[i], c) == current_path(h, cfg, ls[j], a)
            &&& !path_failed(h, cfg, ls[j], a, road(run[i], c))
        }),
{
    hide(server_ok_run);
    assert(lives_at(h, cfg, ls, run, units, i, c)) by {
        reveal(lives_upto);
    }
    assert(run[i].slots.contains_key(c)) by {
        crate::wrote::lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
        assert(led_of(run, units, i).0.who.dom().contains(c));
    }
    lemma_works_served(h, cfg, ls, run, units, i, c);
    lemma_served_road(h, cfg, ls, run, units, i, c);
}

/// ... so of any view whose paths are served.
#[verifier::spinoff_prover]
proof fn lemma_served_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run[i].slots.contains_key(c),
        open_one(run, units, i, c),
        crate::served_paths::paths_served(run[i].slots[c].q, run[i].last_now),
        path_upto(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, i),
        0 <= i,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let a = whole_of(run, units, i)[j];
            &&& road(run[i], c) == current_path(h, cfg, ls[j], a)
            &&& !path_failed(h, cfg, ls[j], a, road(run[i], c))
        }),
{
    assert(due_at(h, cfg, ls, run, units, i, c)) by {
        reveal(path_upto);
    }
    assert(road_view(h, cfg, ls, run, units, i, c)) by {
        reveal(road_upto);
    }
    let ps = run[i].slots[c].q.h3s.conn.paths.paths;
    assert(ps.has(ps.active_spec())) by {
        ps.lemma_wf();
    }
    reveal(due_at);
}

/// And of a datagram's or a pump's unit that found the connection's timers served.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timed_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        open_one(run, units, i, c),
        run[i].slots.contains_key(c),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        lives_upto(h, cfg, ls, run, units, i),
        path_upto(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, i),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let a = whole_of(run, units, i)[j];
            &&& road(run[i], c) == current_path(h, cfg, ls[j], a)
            &&& !path_failed(h, cfg, ls[j], a, road(run[i], c))
        }),
{
    hide(server_ok_run);
    assert(trs_lawful(run[i].slots[c].q.h3s.conn)) by {
        assert(lives_at(h, cfg, ls, run, units, i, c)) by {
            reveal(lives_upto);
        }
        reveal(lives_at);
    }
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    lemma_later_unexpired(run[i].slots[c].q, run[i].last_now);
    lemma_served_road(h, cfg, ls, run, units, i, c);
}

/// So the invariant gives what a transmit's steps take of the view it begins at...
pub proof fn lemma_settled_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        lives_upto(h, cfg, ls, run, units, m),
        path_upto(h, cfg, ls, run, units, m),
        road_upto(h, cfg, ls, run, units, m),
    ensures
        sends_settled_at(h, cfg, ls, run, units, m),
{
    hide(server_ok_run);
    assert forall|c: ConnId| (#[trigger] open_one(run, units, m, c)) && (units[m] matches Unit::Transmit { slot, now } && slot == c) implies ({
        let j = led_of(run, units, m).0.who[c];
        let a = whole_of(run, units, m)[j];
        road(run[m], c) == current_path(h, cfg, ls[j], a) && !path_failed(h, cfg, ls[j], a, current_path(h, cfg, ls[j], a))
    }) by {
        lemma_works_road(h, cfg, ls, run, units, m, c);
    }
    reveal(sends_settled_at);
}

/// ... and all that `dg_left` names of a datagram's unit.
#[verifier::spinoff_prover]
pub proof fn lemma_settled_dg(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        lives_upto(h, cfg, ls, run, units, i),
        path_upto(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, i),
    ensures
        dg_left_at(h, cfg, ls, run, units, i),
{
    hide(server_ok_run);
    assert forall|c: ConnId|
        led_of(run, units, i).0.who.contains_key(c) && crate::paths_run::open_led(run, units, i + 1, c) && #[trigger] dg_case(run, units, i, c)
            && crate::paths_carry::carried(h, cfg, ls, run, units, i, c) && run[i + 1].slots[c] != run[i].slots[c] implies ({
            let g = crate::paths_heard::dg_of(cfg, ls, run, units, h, i, c);
            &&& forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> entry_left(g, k)
            &&& path_failed(h, cfg, g.l, g.b, road(run[i], c)) ==> road(run[i], c) == current_path(h, cfg, g.l, g.b)
        }) by {
        crate::paths_run::lemma_was_open(h, cfg, run, units, i, c);
        assert(open_one(run, units, i, c));
        lemma_works_road(h, cfg, ls, run, units, i, c);
        let g = crate::paths_heard::dg_of(cfg, ls, run, units, h, i, c);
        let j = led_of(run, units, i).0.who[c];
        assert(g.b == whole_of(run, units, i)[j] && g.l == ls[j] && g.h == h && g.cfg == cfg);
    }
    reveal(dg_left_at);
}

/// What the invariant at the end of a run gives: `sends_settled`, and `dg_left`.
pub proof fn lemma_joined_gives(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        joined_upto(h, cfg, ls, run, units, units.len() as int),
    ensures
        sends_settled(h, cfg, ls, run, units),
        dg_left(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    let n = units.len() as int;
    assert forall|i: int| 0 <= i < units.len() implies #[trigger] sends_settled_at(h, cfg, ls, run, units, i) by {
        lemma_path_less(h, cfg, ls, run, units, i, n);
        lemma_settled_sent(h, cfg, ls, run, units, i);
    }
    assert forall|i: int| 0 <= i < units.len() implies #[trigger] dg_left_at(h, cfg, ls, run, units, i) by {
        lemma_path_less(h, cfg, ls, run, units, i, n);
        lemma_settled_dg(h, cfg, ls, run, units, i);
    }
    reveal(dg_left);
}

/// The invariant holds of fewer views.
pub proof fn lemma_path_less(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, n: int)
    requires
        0 <= i <= n,
        lives_upto(h, cfg, ls, run, units, n),
        path_upto(h, cfg, ls, run, units, n),
        road_upto(h, cfg, ls, run, units, n),
    ensures
        lives_upto(h, cfg, ls, run, units, i),
        path_upto(h, cfg, ls, run, units, i),
        road_upto(h, cfg, ls, run, units, i),
{
    reveal(lives_upto);
    reveal(path_upto);
    reveal(road_upto);
}

} // verus!
