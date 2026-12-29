//! A connection whose state was dropped for no ground but time was open at every wait before its time was up (`master::timed_later`): the timer
//! that closed it found it open, and one that is not open never is again.
use vstd::prelude::*;

use crate::blind_gone::{lemma_moved, lemma_rest_else, lemma_rest_last};
use crate::exact::led_of;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

/// Unit `m` found the connection of slot `c` open: so did every view before.
proof fn lemma_open_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, k).0.ls.len(),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !shut_at(run[k], led_of(run, units, k).0, led_of(run, units, m).0.who[c]),
{
    hide(server_ok_run);
    let j = led_of(run, units, m).0.who[c];
    if shut_at(run[k], led_of(run, units, k).0, j) {
        lemma_quiet_on(h, cfg, run, units, k, m, j);
        assert(false);
    }
}

/// The life went at unit `r.0`, whose slot `r.1` a timer had closed at unit `r.2`: with time left on the clock, and no other ground.
#[verifier::spinoff_prover]
proof fn lemma_by_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, j: int, x: Addr) -> (r: (int, ConnId, int))
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        same_life(ts[j], l),
        life_timed(h, ts[j]),
        life_timed(h, l),
        l.acts == whole_of(run, units, units.len() as int)[j],
        one_address(h, l, x),
        l.acts.len() > 0,
        l.acts.last() matches Act::Gone { at } && !gone_else(h, l.acts.drop_last(), at),
        !failed_shut(h, cfg, l, l.acts.drop_last()),
        time_of(h, l.acts.drop_last()) < u64::MAX,
    ensures
        gone_unit(run, units, units.len() as int, j, r.0, r.1),
        timed_slot(run, units, r.2, r.0, r.1),
        strip(l.acts) == strip(ts[j].acts),
        strip(l.acts.drop_last()) == strip(ts[j].acts.drop_last()),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        ts[j].acts.drop_last() == led_of(run, units, r.0).0.ls[j].acts,
{
    hide(server_ok_run);
    let n = units.len() as int;
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let y = ts[j];
    lemma_rest_last(y, l);
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    let (a, g) = (y.acts.drop_last(), l.acts.drop_last());
    assert(a =~= led_of(run, units, i).0.ls[j].acts);
    let at = run[i].hist.len() as int;
    lemma_gone_how(h, cfg, run, units, ts, i, c);
    assert(strip(l.acts) == strip(y.acts)) by {
        reveal(same_life);
    }
    if gone_else(h, a, at) {
        lemma_rest_else(h, a, g, at);
        assert(false);
    }
    if failed_shut(h, cfg, y, a) && crate::moved_over::failed_moved(h, cfg, y, l, a) {
        assert(l == whole(run, units, ts)[j]) by {
            reveal(same_life);
        }
        crate::blind_gone::lemma_rest_failed(h, cfg, y, l, a, g);
        assert(false);
    }
    if moved_about(h, y) {
        lemma_moved(h, y, l);
        assert(false);
    }
    if run[i].last_now == u64::MAX {
        lemma_idled(h, cfg, run, units, i);
        assert(time_of(h, a) == u64::MAX) by {
            reveal(idled_at);
        }
        lemma_blind(h, a);
        lemma_blind(h, g);
        assert(false);
    }
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    (i, c, m)
}

/// A wait of unit `k` before the time was up.
#[verifier::spinoff_prover]
pub proof fn lemma_open_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        0 <= k <= units.len(),
        j < led_of(run, units, k).0.ls.len(),
        timed_later(h, cfg, ls[j], whole_of(run, units, k)[j].len() as int),
        one_clock(h),
    ensures
        !shut_at(run[k], led_of(run, units, k).0, j),
{
    hide(server_ok_run);
    reveal(timed_later);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let l = ls[j];
    let (i, c, m) = lemma_by_timer(h, cfg, run, units, ts, l, j, x);
    lemma_timed_waited(h, cfg, run, units, ts, ls, m, i, c, x, ts[j].acts, l.acts);
    if m < k {
        lemma_wholes_upto(h, cfg, run, units, m, k);
        lemma_wholes_upto(h, cfg, run, units, m, m);
        let (f, g) = (whole_of(run, units, m)[j], whole_of(run, units, k)[j]);
        assert(whole_of(run, units, m).len() == led_of(run, units, m).0.ls.len()) by {
            reveal(wholes);
        }
        lemma_who_back(h, cfg, run, units, m, i, c);
        assert(f.is_prefix_of(g));
        assert(waited_at(h, cfg, l, l.acts.drop_last(), f.len() as int));
        assert(false);
    }
    lemma_open_before(h, cfg, run, units, k, m, c);
}

/// A wait of unit `k` by acts that give no reason why the connection should be over: one that is not open has a reason (`over_why`).
#[verifier::spinoff_prover]
pub proof fn lemma_open_unended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= k <= units.len(),
        j < led_of(run, units, k).0.ls.len(),
        led(led_of(run, units, k).0, j),
        !end_known(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].hist.len() as int),
    ensures
        !shut_at(run[k], led_of(run, units, k).0, j),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let w = led_of(run, units, k).0;
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j;
    if !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open) {
        lemma_led_heard(h, cfg, run, units, k);
        assert(run[k].slots.contains_key(c)) by {
            assert(w.who.dom().contains(c));
            assert(run[k].slots.dom().contains(c));
        }
        crate::moved_over::lemma_end_moves(h, cfg, run, units, ts, k, c);
        let (a, b) = (w.ls[j].acts, whole_of(run, units, k)[j]);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        lemma_wholes_upto(h, cfg, run, units, k, units.len() as int);
        assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
            reveal(wholes);
        }
        assert(ls[j] == (Life { acts: ls[j].acts, ..ts[j] })) by {
            reveal(same_life);
        }
        assert(ls[j] == whole(run, units, ts)[j]) by {
            reveal(same_life);
        }
        assert(b.is_prefix_of(ls[j].acts)) by {
            reveal(wholes);
        }
        crate::blind_gone::lemma_rest_end(h, cfg, ts[j], ls[j], a, b, run[k].hist.len() as int);
        assert(false);
    }
}

} // verus!
