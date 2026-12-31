//! The joined induction over the run (docs/areas/cl-recpaths.md): from the invariant at view `m` (`settled_run::joined_upto`) to the
//! one at `m + 1`. One case of one kind of unit is not proved, and every lemma here that needs it asks for it by name
//! (`dg_moved_fine`): a datagram's unit that takes the connection to another path, one that cannot be used.
use vstd::prelude::*;

use crate::chal_run::{chals_upto, sends_settled, sends_settled_at};
use crate::chal_live_run::lives_upto;
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::pathed::road;
use crate::road_upto::{road_upto, rtts_upto};
use crate::road_joined::road_left;
use crate::rtts_step::{dg_left, dg_left_at};
use crate::settled_due::on_path;
use crate::settled_run::{due_at, joined_upto, path_upto, waits_at};
use crate::theorem::*;
use crate::ConnId;

verus! {

/// The one fact not proved: where a datagram's unit took the connection to another path, one that cannot be used, the path's
/// address has not failed, or the time of the path is over.
#[verifier::opaque]
pub open spec fn dg_moved_fine(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int) -> bool {
    forall|c: ConnId|
        (units[m] is Datagram || units[m] is Pump) && #[trigger] open_one(run, units, m, c) && open_one(run, units, m + 1, c)
            && run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() != run[m].slots[c].q.h3s.conn.paths.paths.active_spec()
            && !quic::path::usable(on_path(run, m + 1, c)) ==> due_at(h, cfg, ls, run, units, m + 1, c)
}

/// The waits of a connection's challenges at the next view, by the kind of unit.
#[verifier::spinoff_prover]
proof fn lemma_waits_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        open_one(run, units, m + 1, c),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
    ensures
        waits_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    if !led_of(run, units, m).0.who.contains_key(c) {
        crate::settled_waits::lemma_waits_born(h, cfg, ls, run, units, m, c);
        return;
    }
    crate::chal_live_run::lemma_was(h, cfg, run, units, m, c);
    lemma_at(h, cfg, ls, run, units, m, c);
    match units[m] {
        Unit::Transmit { slot, now } => {
            if slot == c {
                crate::settled_waits::lemma_waits_own(h, cfg, ls, run, units, m, c, now);
            } else {
                crate::settled_waits::lemma_waits_else(h, cfg, ls, run, units, m, c, slot, now);
            }
        },
        _ => {
            crate::settled_waits::lemma_waits_other(h, cfg, ls, run, units, m, c);
        },
    }
}

/// What the joined invariant says of one connection open at view `m`.
#[verifier::spinoff_prover]
proof fn lemma_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        0 <= m,
        joined_upto(h, cfg, ls, run, units, m),
        open_one(run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m, c),
        crate::chal_live_run::lives_at(h, cfg, ls, run, units, m, c),
        crate::chal_run::chals_at(h, cfg, ls, run, units, m, c),
        crate::gone_paths::rtts_at(h, cfg, ls, run, units, m, c),
        crate::road_upto::road_view(h, cfg, ls, run, units, m, c),
{
    reveal(path_upto);
    reveal(lives_upto);
    reveal(chals_upto);
    reveal(rtts_upto);
    reveal(road_upto);
}

/// Another connection's transmit leaves the slot and its acts.
#[verifier::spinoff_prover]
proof fn lemma_due_else(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, e: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: e, now }),
        e != c,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    crate::chal_live_run::lemma_else_same(h, cfg, run, units, m, c, e, now);
    lemma_else_clock(h, cfg, run, units, m, e, now);
    reveal(due_at);
}

proof fn lemma_else_clock(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, e: ConnId, now: u64)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: e, now }),
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

/// The active path at the next view is settled or its time over, by the kind of unit.
#[verifier::spinoff_prover]
proof fn lemma_due_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        open_one(run, units, m + 1, c),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        crate::chal_live_run::lives_at(h, cfg, ls, run, units, m + 1, c),
        dg_moved_fine(h, cfg, ls, run, units, m),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    if !led_of(run, units, m).0.who.contains_key(c) {
        crate::settled_due::lemma_due_born(h, cfg, ls, run, units, m, c);
        return;
    }
    crate::chal_live_run::lemma_was(h, cfg, run, units, m, c);
    lemma_at(h, cfg, ls, run, units, m, c);
    match units[m] {
        Unit::Transmit { slot, now } => {
            if slot == c {
                crate::settled_due::lemma_due_own(h, cfg, ls, run, units, m, c, now);
            } else {
                lemma_due_else(h, cfg, ls, run, units, m, c, slot, now);
            }
        },
        Unit::Timer { .. } => {
            crate::settled_due::lemma_due_timer(h, cfg, ls, run, units, m, c);
        },
        Unit::Datagram { .. } | Unit::Pump { .. } => {
            if run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() == run[m].slots[c].q.h3s.conn.paths.paths.active_spec()
                || quic::path::usable(on_path(run, m + 1, c)) {
                crate::settled_due::lemma_due_dgram(h, cfg, ls, run, units, m, c);
            } else {
                reveal(dg_moved_fine);
            }
        },
        _ => {
            crate::settled_due::lemma_due_quiet(h, cfg, ls, run, units, m, c);
        },
    }
}

/// The last part of the invariant, of one connection at the next view.
#[verifier::spinoff_prover]
proof fn lemma_path_one(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        lives_upto(h, cfg, ls, run, units, m + 1),
        dg_moved_fine(h, cfg, ls, run, units, m),
        open_one(run, units, m + 1, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
{
    assert(crate::chal_live_run::lives_at(h, cfg, ls, run, units, m + 1, c)) by {
        reveal(lives_upto);
    }
    lemma_waits_next(h, cfg, ls, run, units, m, c);
    lemma_due_next(h, cfg, ls, run, units, m, c);
}

/// An invariant of each open connection up to a view, and at the next.
#[verifier::spinoff_prover]
proof fn lemma_path_add(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        path_upto(h, cfg, ls, run, units, m),
        forall|c: ConnId| #[trigger] open_one(run, units, m + 1, c) ==> due_at(h, cfg, ls, run, units, m + 1, c)
            && waits_at(h, cfg, ls, run, units, m + 1, c),
    ensures
        path_upto(h, cfg, ls, run, units, m + 1),
{
    reveal(path_upto);
}

/// The last part of the invariant, one view on.
#[verifier::spinoff_prover]
proof fn lemma_path_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        sends_settled_at(h, cfg, ls, run, units, m),
        lives_upto(h, cfg, ls, run, units, m + 1),
        dg_moved_fine(h, cfg, ls, run, units, m),
    ensures
        path_upto(h, cfg, ls, run, units, m + 1),
{
    assert forall|c: ConnId| #[trigger] open_one(run, units, m + 1, c) implies due_at(h, cfg, ls, run, units, m + 1, c)
        && waits_at(h, cfg, ls, run, units, m + 1, c) by {
        lemma_path_one(h, cfg, ls, run, units, m, c);
    }
    lemma_path_add(h, cfg, ls, run, units, m);
}

/// The round trips, one view on, by the delivered datagrams of the units before it.
#[verifier::spinoff_prover]
proof fn lemma_rtts_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        road_upto(h, cfg, ls, run, units, m + 1),
    ensures
        rtts_upto(h, cfg, ls, run, units, m + 1),
{
    crate::paths_cases::lemma_open_carried(h, cfg, ls, run, units);
    assert(crate::paths_all::open_carried_upto(h, cfg, ls, run, units, units.len() as int)) by {
        reveal(crate::paths_all::open_carried);
        reveal(crate::paths_all::open_carried_upto);
    }
    assert forall|i: int| 0 <= i < m + 1 implies #[trigger] dg_left_at(h, cfg, ls, run, units, i) by {
        crate::settled_run::lemma_path_less(h, cfg, ls, run, units, i, m);
        crate::settled_run::lemma_settled_dg(h, cfg, ls, run, units, i);
    }
    crate::rtts_step::lemma_rtts_next(h, cfg, ls, run, units, m + 1);
}

/// The joined invariant, one view on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_joined_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        road_left(h, cfg, ls, run, units),
        0 <= m < units.len(),
        joined_upto(h, cfg, ls, run, units, m),
        dg_moved_fine(h, cfg, ls, run, units, m),
    ensures
        joined_upto(h, cfg, ls, run, units, m + 1),
{
    hide(server_ok_run);
    crate::road_joined::lemma_road_on(h, cfg, ls, run, units, m);
    crate::settled_run::lemma_settled_sent(h, cfg, ls, run, units, m);
    crate::chal_run::lemma_chals_step(h, cfg, ls, run, units, m);
    crate::chal_live_run::lemma_lives_step(h, cfg, ls, run, units, m);
    lemma_rtts_on(h, cfg, ls, run, units, m);
    lemma_path_next(h, cfg, ls, run, units, m);
}

/// At the first view no connection is open.
#[verifier::spinoff_prover]
proof fn lemma_joined_first(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        joined_upto(h, cfg, ls, run, units, 0),
{
    assert forall|c: ConnId| !#[trigger] open_one(run, units, 0, c) by {}
    reveal(road_upto);
    reveal(rtts_upto);
    reveal(chals_upto);
    reveal(lives_upto);
    reveal(path_upto);
}

proof fn lemma_joined_to(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        road_left(h, cfg, ls, run, units),
        0 <= m <= units.len(),
        forall|i: int| 0 <= i < units.len() ==> #[trigger] dg_moved_fine(h, cfg, ls, run, units, i),
    ensures
        joined_upto(h, cfg, ls, run, units, m),
    decreases m,
{
    hide(server_ok_run);
    if m == 0 {
        lemma_joined_first(h, cfg, ls, run, units);
    } else {
        lemma_joined_to(h, cfg, ls, run, units, m - 1);
        lemma_joined_next(h, cfg, ls, run, units, m - 1);
    }
}

/// So, but for that one case, the sends are settled and the delivered datagrams' round trips follow, of the road's premise alone.
pub(crate) proof fn lemma_joined_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        road_left(h, cfg, ls, run, units),
        forall|i: int| 0 <= i < units.len() ==> #[trigger] dg_moved_fine(h, cfg, ls, run, units, i),
    ensures
        sends_settled(h, cfg, ls, run, units),
        dg_left(h, cfg, ls, run, units),
{
    lemma_joined_to(h, cfg, ls, run, units, units.len() as int);
    crate::settled_run::lemma_joined_gives(h, cfg, ls, run, units);
}

} // verus!
