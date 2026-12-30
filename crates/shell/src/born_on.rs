//! No connection begins once the server was asked to stop (`master::act_ok`, its first act; RFC 9114 §5.2). docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::named::*;
use crate::strip::*;
use crate::taken::{lemma_added, took};
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::route::SpecRoute;

verus! {

/// An observation adds what it observed, a dropped datagram itself.
#[verifier::spinoff_prover]
proof fn lemma_stop_one(old: SpecServer, u: Unit, new: SpecServer, i: int)
    requires
        unit_step(old, u, new),
        u is Observe || u is Dropped,
        old.hist.len() <= i < new.hist.len(),
        new.hist[i] is Stop,
    ensures
        u == (Unit::Observe { e: Ev::Stop }),
{
    hide(dispatch_ok);
    hide(sent_ok);
    hide(units_frame);
}

/// Only an observation adds a request to stop.
#[verifier::spinoff_prover]
proof fn lemma_stop_unit(old: SpecServer, u: Unit, new: SpecServer, i: int)
    requires
        unit_step(old, u, new),
        old.hist.len() <= i < new.hist.len(),
        new.hist[i] is Stop,
    ensures
        u == (Unit::Observe { e: Ev::Stop }),
{
    hide(unit_step);
    hide(dispatch_ok);
    hide(sent_ok);
    hide(crate::taken::took);
    hide(crate::taken::sent_by);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new)) by {
                reveal(unit_step);
            }
            crate::taken::lemma_dispatch_adds(old, d, from, now, rnd, new);
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new)) by {
                reveal(unit_step);
            }
            crate::taken::lemma_transmit_adds(old, slot, now, new);
        },
        Unit::Observe { .. } | Unit::Dropped { .. } => lemma_stop_one(old, u, new, i),
        Unit::Told { .. } => {
            assert(new.hist == old.hist) by {
                reveal(unit_step);
            }
        },
        _ => crate::taken::lemma_quiet_unit(old, u, new),
    }
}

/// A view that is not stopping was not asked to.
#[verifier::spinoff_prover]
proof fn lemma_not_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        !run[k].stop,
    ensures
        !stopped(h, run[k].hist.len() as int),
{
    hide(server_ok_run);
    if stopped(h, run[k].hist.len() as int) {
        let i = choose|i: int| 0 <= i < run[k].hist.len() && i < h.len() && #[trigger] h[i] is Stop;
        assert(run[0].hist[0] is Start && run[0].hist.len() == 1);
        crate::taken::lemma_prefix(h, cfg, run, units, 0);
        assert(h.take(1)[0] == h[0]);
        let m = lemma_added(h, cfg, run, units, i);
        assert(unit_ok(run[m], units[m], run[m + 1]));
        lemma_stop_unit(run[m], units[m], run[m + 1], i);
        if k <= m {
            crate::named::lemma_later(h, cfg, run, units, k, m);
        } else {
            lemma_asked_from(h, cfg, run, units, m, k);
        }
    }
}

/// Once asked, it stops for good.
proof fn lemma_asked_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < k <= units.len(),
        units[m] == (Unit::Observe { e: Ev::Stop }),
    ensures
        run[k].stop,
    decreases k,
{
    hide(unit_ok);
    assert(unit_ok(run[k - 1], units[k - 1], run[k - 1 + 1]));
    crate::compose::lemma_units_frame(run[k - 1], units[k - 1], run[k]);
    if m < k - 1 {
        lemma_asked_from(h, cfg, run, units, m, k - 1);
    }
}

/// A server asked to stop makes no connection.
#[verifier::spinoff_prover]
proof fn lemma_takes_new(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_step(old, u, new),
        !crate::once::makes_none(old, u, new),
    ensures
        !old.stop,
{
}

/// The first act of a life.
#[verifier::opaque]
pub open spec fn begun_asked(h: Seq<Ev>, l: Life) -> bool {
    !stopped(h, born(l))
}

#[verifier::spinoff_prover]
pub proof fn lemma_begun_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        begun_asked(h, ls[j]),
{
    hide(server_ok_run);
    reveal(begun_asked);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let n = units.len() as int;
    let l = ls[j];
    assert(run[n].hist == h);
    assert(life_told(h, run[n].cfg, l)) by {
        lemma_led_heard(h, cfg, run, units, n);
        reveal(heard_ok);
        reveal(lives_are);
    }
    crate::once::lemma_born_of(h, run[n].cfg, l);
    let at = born(l);
    assert(run[0].hist[0] is Start && run[0].hist.len() == 1);
    crate::taken::lemma_prefix(h, cfg, run, units, 0);
    assert(h.take(1)[0] == h[0]);
    let k = lemma_added(h, cfg, run, units, at);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    if crate::once::makes_none(old, u, new) {
        crate::once::lemma_none_begins(h, cfg, run, units, ls, k, j);
    } else {
        assert(unit_ok(run[k], units[k], run[k + 1]));
        lemma_takes_new(old, u, new);
        lemma_not_asked(h, cfg, run, units, k);
    }
}

/// And of the same life with loss recovery's acts.
pub proof fn lemma_asked_whole(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
        l.acts.len() > 0 && m.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        m.acts[0] is Opened || m.acts[0] is Refused,
        begun_asked(h, l),
    ensures
        begun_asked(h, m),
{
    reveal(begun_asked);
    reveal(same_life);
    lemma_strip_len(l.acts);
    lemma_strip_len(m.acts);
    assert(blank(m.acts[0]) == blank(l.acts[0]));
}

} // verus!
