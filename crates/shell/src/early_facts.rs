//! What the lemmas of `gone_early` and `early_period` are handed, each in a lemma of its own: in their module, so that what these unfold stays out
//! of the others' context, and a second `hide` or `reveal` in a big lemma costs much.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::lemma_blind_closed;
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{ended_first, first_ended, took_far};
use crate::gone_held::*;
use crate::gone_kept::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::slept::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use crate::idled::lemma_idled;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ts),
    ensures
        server_ok_run(h, cfg, run, units),
{
    reveal(run_told);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lifted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
    ensures
        run_told(h, cfg, run, units, ts),
        server_ok_run(h, cfg, run, units),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        ls[j].acts.len() > 0 && ls[j].acts.last() == (Act::Gone { at: run[i].hist.len() as int }),
        strip(ls[j].acts) == strip(ts[j].acts),
        strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        0 <= i < units.len() && run[i].slots.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !moved_about(h, ts[j]),
{
    reveal(lift_from);
    reveal(run_told);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_first_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, m: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_far(h, ts[j].acts.drop_last(), v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
{
    reveal(lift_from);
    reveal(run_told);
    crate::gone_first::lemma_run_first(h, cfg, run, units, ls, m, i, c, j, x, v);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_kept_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, p: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        p < units.len(),
        ends_unit(run, m, p, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        crate::gone_first::ended_by(run, units, m, c),
        !quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> crate::gone::times_out(run[m], units[m], run[m + 1], c),
    ensures
        state_told(run[p].hist, run[p].last_now, since_to(run, units, p, c, Some(end_of(run, m, c)), None), run[p].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[p].hist, run[p].last_now,
            crate::gone_kept::drained(since_to(run, units, p, c, Some(end_of(run, m, c)), None)), run[p].slots[c].q.h3s.conn),
{
    reveal(run_told);
    crate::gone_first::lemma_first_kept(h, cfg, run, units, m, p, c);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lasts_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, p: int, c: ConnId,
    v: int, x: Addr, j: int, f: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        p < units.len(),
        ends_unit(run, m, p, c),
        run[m].slots.contains_key(c),
        led_of(run, units, p).0.who[c] == j,
        last_word(led_of(run, units, p).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        f == whole_of(run, units, m + 1)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        end_of(run, m, c) <= run[p].last_now,
    ensures
        time_of(h, f) + kept_for(h, cfg, ls[j], f, false) <= run[p].last_now,
{
    reveal(run_told);
    crate::gone_lift::lemma_lasts_pto(h, cfg, run, units, ls, m, p, c, v, x, j, f);
}

/// `gone_woken::lemma_unfit_at` of a told run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, q: int, i: int, c: ConnId,
    j: int, x: Addr, n: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= q < units.len(),
        0 <= i <= units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= n <= run[q].hist.len(),
        last_tick(ls[j].acts.drop_last()) matches Some(t) && bytes_from(h, cfg, ls[j], t as nat, x) <= bytes_from(h, cfg, ls[j], n as nat, x)
            && bytes_from(h, cfg, ls[j], n as nat, x) <= u64::MAX / 4,
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t as nat, x),
{
    reveal(run_told);
    crate::gone_woken::lemma_unfit_at(h, cfg, run, units, ts, ls, q, i, c, j, x, n);
}

/// What `ended_first` says of the period and of the acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_parts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act)
    requires
        ended_first(h, cfg, run, units, l, m, c, j, y),
    ensures
        ({
            let q = whole_of(run, units, m)[j];
            let xs = led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int);
            let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
            &&& xs.len() > 0 && xs[0] == y
            &&& forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent)
            &&& q.len() > 0 && time_of(h, q) == run[m].last_now
            &&& after_first(whole_of(run, units, m + 1)[j], q, moved(q, xs[0]))
            &&& pto == u64::MAX || 3 * pto >= ended_for(h, cfg, l, q.push(moved(q, xs[0])), false)
        }),
{
    reveal(ended_first);
    reveal(first_ended);
}

/// A later view has seen no less of the history.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_hist_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= q <= units.len(),
    ensures
        run[p].hist.len() <= run[q].hist.len(),
{
    crate::named::lemma_later(h, cfg, run, units, p, q);
    reveal(crate::named::later);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_in_world(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
    ensures
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
{
    lemma_led_heard(h, cfg, run, units, m);
    reveal(world_ok);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_first_act(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        led_of(run, units, i).0.ls[j].acts.len() > 0,
    ensures
        led_of(run, units, i).0.ls[j].acts[0] is Opened || led_of(run, units, i).0.ls[j].acts[0] is Refused,
{
    lemma_led_heard(h, cfg, run, units, i);
    assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= units.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
    ensures
        strip(whole_of(run, units, p)[j]) == strip(led_of(run, units, p).0.ls[j].acts),
        starts(whole_of(run, units, p)[j]),
        starts(led_of(run, units, p).0.ls[j].acts),
{
    lemma_wholes_upto(h, cfg, run, units, p, p);
    lemma_led_heard(h, cfg, run, units, p);
    reveal(wholes);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
    ensures
        time_of(h, led_of(run, units, p).0.ls[j].acts) == run[p].last_now,
{
    lemma_idled(h, cfg, run, units, p);
    reveal(crate::idled::idled_at);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_count_upto(h: Seq<Ev>, e: Seq<Act>, v: int, k: PacketKind)
    requires
        0 <= v <= e.len(),
    ensures
        count_of(pkts(h, e.take(v)), k) <= count_of(pkts(h, e), k),
{
    crate::act_ok::lemma_pkts_prefix(h, e, v);
    let (y, z) = (pkts(h, e.take(v)), pkts(h, e));
    let rest = z.skip(y.len() as int);
    assert(y + rest =~= z);
    crate::gone_pn::lemma_count_add(y, rest, k);
}

/// A life's acts at an earlier view are the first of those at a later one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_life_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= n <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < led_of(run, units, n).0.ls.len(),
        led_of(run, units, k).0.ls[j].acts.len() <= led_of(run, units, n).0.ls[j].acts.len(),
        led_of(run, units, n).0.ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
{
    hide(server_ok_run);
    crate::waited_lives::lemma_life_kept(h, cfg, run, units, k, n, j);
    reveal(crate::named::later);
}

/// Numbers that a space has no more of are an end that the acts show.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_spent_told(h: Seq<Ev>, a: Seq<Act>, at: int, k: PacketKind)
    requires
        count_of(pkts(h, a), k) >= spent_count(k),
    ensures
        end_told_late(h, a, at),
{
    reveal(end_told_late);
}

} // verus!
