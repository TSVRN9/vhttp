//! The account the server keeps of itself (docs/master-theorem.md MC-8): the run and the lives, each turn's the last one's and more. The
//! existentials of `server_ok` and `accounted` could name another run at every turn; `accounted_by` names this one, and `goes_on` says
//! that it only grows.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::challenged::*;
#[cfg(verus_keep_ghost)]
use crate::compose::{explained, ran};
use crate::draws::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;

verus! {

/// A run, its units, and the lives of its connections.
pub struct Story {
    pub run: Seq<SpecServer>,
    pub units: Seq<Unit>,
    pub ls: Seq<Life>,
}

/// `y` explains `h` and accounts for it: `server_ok` and `accounted`, of this run and these lives.
#[verifier::opaque]
pub open spec fn accounted_by(h: Seq<Ev>, cfg: SpecConfig, y: Story) -> bool {
    server_ok_run(h, cfg, y.run, y.units) && lives_told(h, cfg, y.ls) && acts_logged(y.run, y.ls) && conns_told(
        y.run,
        y.run.len() - 1,
        h,
        cfg,
        y.ls,
    )
}

/// `z` is `y` and what came after it: no step is another, and each life is the one it was, with more acts (`grows`).
#[verifier::opaque]
pub open spec fn goes_on(y: Story, z: Story) -> bool {
    y.run.is_prefix_of(z.run) && y.units.is_prefix_of(z.units) && grows(y.ls, z.ls)
}

/// What the server knows of the lives `r` between two turns, when every draw of its history is spent.
#[verifier::opaque]
pub open spec fn led_ok(v: SpecServer, run: Seq<SpecServer>, r: Led) -> bool {
    &&& lives_at(v, 3 * v.hist.len() as int, r)
    &&& acts_logged(run, r.0.ls)
    &&& conns_told(run, run.len() - 1, v.hist, v.cfg, r.0.ls)
    &&& leads_told(run, run.len() - 1, r.0)
}

/// The units after `units0` begin with a clock read.
pub open spec fn clocked_first(units0: Seq<Unit>, units: Seq<Unit>) -> bool {
    units0.len() < units.len() && (units[units0.len() as int] matches Unit::Observe { e } && e is Clock)
}

/// They do, or none of them draws.
pub open spec fn turn_begun(units0: Seq<Unit>, units: Seq<Unit>) -> bool {
    clocked_first(units0, units) || forall|k: int| units0.len() <= k < units.len() ==> !draws(#[trigger] units[k])
}

pub proof fn lemma_goes_refl(y: Story)
    ensures
        goes_on(y, y),
{
    reveal(goes_on);
    lemma_grows_refl(y.ls);
}

pub proof fn lemma_clocked_on(units0: Seq<Unit>, run2: Seq<SpecServer>, units2: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<crate::fair::Turn>)
    requires
        clocked_first(units0, units2),
        ran(run2, units2, run, units, t),
    ensures
        clocked_first(units0, units),
{
    reveal(ran);
    assert(units.take(units2.len() as int)[units0.len() as int] == units[units0.len() as int]);
}

pub proof fn lemma_ran_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<crate::fair::Turn>)
    requires
        ran(run0, units0, run, units, t),
    ensures
        run0.is_prefix_of(run) && units0.is_prefix_of(units),
{
    reveal(ran);
}

// ---- the draws of a turn come after its clock read -----------------------------------------------------------------------

/// The event `h[m]` that unit `n` recorded stays where it is.
proof fn lemma_event_stays(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= n < k <= units.len(),
        units[n] matches Unit::Observe { e } && e is Clock,
    ensures
        run[n].hist.len() < run[k].hist.len(),
        run[k].hist[run[n].hist.len() as int] is Clock,
    decreases k,
{
    let m = run[n].hist.len() as int;
    if k == n + 1 {
        assert(unit_ok(run[n], units[n], run[n + 1]));
        let e = units[n]->Observe_e;
        assert(run[n + 1].hist == run[n].hist.push(e));
    } else {
        lemma_event_stays(h, cfg, run, units, n, k - 1);
        assert(units[k - 1] == units[k - 1]);
        assert(run[(k - 1) + 1].hist.take(run[k - 1].hist.len() as int) == run[k - 1].hist);
        assert(run[k].hist.take(run[k - 1].hist.len() as int)[m] == run[k].hist[m]);
        assert(run[k - 1].hist.len() <= run[k].hist.len());
    }
}

/// A draw taken where `h[m]` is a clock read is a later one.
proof fn lemma_draw_later(h: Seq<Ev>, u: Unit, at: (int, int), m: int)
    requires
        drew_at(h, u, at),
        0 <= m < h.len() && h[m] is Clock,
    ensures
        3 * m <= rank(at),
{
    let q = at.0;
    assert(turn_draw(h, q)) by {
        match u {
            Unit::Datagram { rnd, .. } | Unit::Pump { rnd, .. } => {
                let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2);
                assert(half_at(h, q, false, p));
            },
            _ => {},
        }
    }
    if q < m {
        assert(!(h[m] is Clock));
    }
}

/// What of `server_ok_run` is read here.
proof fn lemma_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
        draws_once(run, units),
{
}

#[verifier::spinoff_prover]
proof fn lemma_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, units0: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        units0.is_prefix_of(units),
        turn_begun(units0, units),
    ensures
        draws_from(run, units, units0.len() as int, 3 * run[units0.len() as int].hist.len() as int),
{
    lemma_shape(h, cfg, run, units);
    let n = units0.len() as int;
    let m = run[n].hist.len() as int;
    assert forall|k: int| n <= k < units.len() && draws(#[trigger] units[k]) implies 3 * m <= rank(parts_of(run, units)[k]) by {
        lemma_taken_to(run, units, k);
        lemma_event_stays(h, cfg, run, units, n, k);
        lemma_draw_later(run[k].hist, units[k], parts_of(run, units)[k], m);
    }
}

// ---- the account -----------------------------------------------------------------------------------------------------------

/// The lives of a run from its start.
#[verifier::spinoff_prover]
pub proof fn lemma_story_boot(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>) -> (r: Led)
    requires
        explained(v, run, units),
    ensures
        led_ok(v, run, r),
{
    hide(server_ok_run);
    hide(lives_at);
    reveal(explained);
    reveal(led_ok);
    lemma_wrote_run(v.hist, v.cfg, run, units)
}

/// Lives stay logged in a longer run.
#[verifier::spinoff_prover]
proof fn lemma_logged_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, ls: Seq<Life>)
    requires
        acts_logged(run0, ls),
        run0.is_prefix_of(run),
    ensures
        acts_logged(run, ls),
{
    reveal(acts_logged);
    assert forall|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies (ls[j].acts[i] matches Act::Sent {
        at,
        ps,
        ..
    } ==> logged_in(run, at, ps)) by {
        if let Act::Sent { at, ps, .. } = ls[j].acts[i] {
            assert(logged_in(run0, at, ps));
            let (k, c, m) = choose|k: int, c: quic::route::ConnId, m: int|
                0 <= k < run0.len() - 1 && #[trigger] logged_since(run0[k], run0[k + 1], c, m, at, ps);
            assert(logged_since(run[k], run[k + 1], c, m, at, ps));
        }
    }
    assert forall|j: int| 0 <= j < ls.len() && unheard(#[trigger] ls[j]) implies unheard_in(run, ls[j]) by {
        assert(unheard_in(run0, ls[j]));
        let k = choose|k: int| 0 <= k < run0.len() - 1 && #[trigger] unheard_born(run0[k], run0[k + 1], ls[j]);
        assert(unheard_born(run[k], run[k + 1], ls[j]));
    }
}

/// What is told of the connections of the views to `m` is told of them in a longer run.
#[verifier::spinoff_prover]
proof fn lemma_conns_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, m: int, h: Seq<Ev>, cfg: SpecConfig, w: World)
    requires
        0 <= m < run0.len(),
        run0.is_prefix_of(run),
        conns_told(run0, m, h, cfg, w.ls),
        leads_told(run0, m, w),
    ensures
        conns_told(run, m, h, cfg, w.ls),
        leads_told(run, m, w),
{
    reveal(conns_told);
    reveal(leads_told);
    assert forall|k: int, c: quic::route::ConnId| 0 <= k <= m && #[trigger] run[k].slots.contains_key(c) implies exists|j: int, b: int|
        0 <= j < w.ls.len() && #[trigger] conn_told(run, h, cfg, w.ls[j], b, k, c) by {
        assert(run0[k].slots.contains_key(c));
        let (j, b) = choose|j: int, b: int| 0 <= j < w.ls.len() && #[trigger] conn_told(run0, h, cfg, w.ls[j], b, k, c);
        lemma_made_on(run0, run, b, k, c);
        assert(conn_told(run, h, cfg, w.ls[j], b, k, c));
    }
    assert forall|c: quic::route::ConnId| #[trigger] w.who.contains_key(c) implies exists|b: int| #[trigger] made_at(run, b, m, c) && begun_as(
        run[b],
        run[b + 1],
        c,
        w.ls[w.who[c]],
    ) by {
        let b = choose|b: int| #[trigger] made_at(run0, b, m, c) && begun_as(run0[b], run0[b + 1], c, w.ls[w.who[c]]);
        lemma_made_on(run0, run, b, m, c);
    }
}

proof fn lemma_made_on(run0: Seq<SpecServer>, run: Seq<SpecServer>, b: int, k: int, c: quic::route::ConnId)
    requires
        run0.is_prefix_of(run),
        made_at(run0, b, k, c),
    ensures
        made_at(run, b, k, c),
        run[b] == run0[b] && run[b + 1] == run0[b + 1] && run[k] == run0[k],
{
    assert forall|i: int| b < i <= k implies (#[trigger] run[i]).slots.contains_key(c) by {
        assert(run0[i].slots.contains_key(c));
    }
}

/// The lives a turn on: those there were, and what the turn added.
#[verifier::spinoff_prover]
pub proof fn lemma_story_on(v0: SpecServer, run0: Seq<SpecServer>, units0: Seq<Unit>, r0: Led, v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    -> (r: Led)
    requires
        explained(v0, run0, units0),
        led_ok(v0, run0, r0),
        explained(v, run, units),
        run0.is_prefix_of(run) && units0.is_prefix_of(units),
        turn_begun(units0, units),
    ensures
        led_ok(v, run, r),
        goes_on(Story { run: run0, units: units0, ls: r0.0.ls }, Story { run, units, ls: r.0.ls }),
{
    hide(lives_at);
    reveal(explained);
    reveal(led_ok);
    let k0 = units0.len() as int;
    lemma_shape(v0.hist, v0.cfg, run0, units0);
    lemma_shape(v.hist, v.cfg, run, units);
    assert(run[k0] == v0);
    lemma_after(v.hist, v.cfg, run, units, units0);
    lemma_logged_on(run0, run, r0.0.ls);
    lemma_conns_on(run0, run, k0, v0.hist, v0.cfg, r0.0);
    let r = lemma_wrote_from(v.hist, v.cfg, run, units, k0, 3 * v0.hist.len() as int, r0, run.len() - 1);
    lemma_lives_late(v, bound(run, units, k0, 3 * v0.hist.len() as int, run.len() - 1), r);
    reveal(goes_on);
    r
}

/// Several stretches of a turn, the first begun by its clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_story_turn(v0: SpecServer, run0: Seq<SpecServer>, units0: Seq<Unit>, r0: Led, run2: Seq<SpecServer>, units2: Seq<Unit>,
    runt: Seq<SpecServer>, unitst: Seq<Unit>, v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, a: Option<crate::fair::Turn>, b: Option<
        crate::fair::Turn,
    >, c: Option<crate::fair::Turn>) -> (r: Led)
    requires
        explained(v0, run0, units0),
        led_ok(v0, run0, r0),
        explained(v, run, units),
        ran(run0, units0, run2, units2, a) && ran(run2, units2, runt, unitst, b) && ran(runt, unitst, run, units, c),
        clocked_first(units0, units2),
    ensures
        led_ok(v, run, r),
        goes_on(Story { run: run0, units: units0, ls: r0.0.ls }, Story { run, units, ls: r.0.ls }),
{
    lemma_ran_prefix(run0, units0, run2, units2, a);
    lemma_ran_prefix(run2, units2, runt, unitst, b);
    lemma_ran_prefix(runt, unitst, run, units, c);
    lemma_clocked_on(units0, run2, units2, runt, unitst, b);
    lemma_clocked_on(units0, runt, unitst, run, units, c);
    lemma_story_on(v0, run0, units0, r0, v, run, units)
}

/// They account for the history.
#[verifier::spinoff_prover]
pub proof fn lemma_story_told(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, r: Led)
    requires
        explained(v, run, units),
        led_ok(v, run, r),
    ensures
        accounted_by(v.hist, v.cfg, Story { run, units, ls: r.0.ls }),
        accounted(v.hist, v.cfg),
        run.last() == v,
{
    hide(server_ok_run);
    reveal(explained);
    reveal(accounted_by);
    reveal(led_ok);
    lemma_accounted(v, run, units, r);
}

} // verus!
