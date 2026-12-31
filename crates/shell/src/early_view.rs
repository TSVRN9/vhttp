//! For `gone_early`: what the views of the run at a clock read, and at the read before it, say of a close held back.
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
use crate::early_facts::*;
use crate::early_period::*;
use crate::gone_early::{closed_early, early_close_at, timely_since};
use crate::woven::*;
use crate::wrote::*;
use crate::idled::lemma_idled;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The clock at view `p`, whose whole acts are the first `v` of `e`, and whose acts show no more than those.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int, e: Seq<Act>, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= units.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= v <= e.len(),
        whole_of(run, units, p)[j] == e.take(v),
    ensures
        ({
            let a = led_of(run, units, p).0.ls[j].acts;
            &&& starts(a)
            &&& time_of(h, e.take(v)) == run[p].last_now
            &&& asked_ever(h, a) ==> asked_ever(h, e)
            &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) <= count_of(pkts(h, e), k)
        }),
{
    hide(server_ok_run);
    let a = led_of(run, units, p).0.ls[j].acts;
    lemma_view_acts(h, cfg, run, units, p, j);
    let t = e.take(v);
    crate::gone_lift::lemma_why_blind(h, a, t, 0);
    lemma_view_now(h, cfg, run, units, p, c, j);
    assert(t.is_prefix_of(e));
    if asked_ever(h, t) {
        crate::gone_told::lemma_ever_later(h, t, e);
    }
    assert forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) <= count_of(pkts(h, e), k) by {
        lemma_count_upto(h, e, v, k);
    }
}

/// A read whose view had the slot neither held back nor open: nothing having ended the connection by view `i`, there is none.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_early_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, p: int, k: int, s: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= p < i,
        stays(run, c, p, i),
        units[p] == (Unit::Observe { e: h[k] }),
        h[k] is Clock,
        !(run[p].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        0 <= v < ls[j].acts.drop_last().len(),
        whole_of(run, units, p)[j] == ls[j].acts.drop_last().take(v),
        time_of(h, ls[j].acts.drop_last().take(v)) < time_of(h, ls[j].acts.drop_last().take(s + 1)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(s + 1), false),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int, s),
        !token_came(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        false,
{
    hide(server_ok_run);
    let e = ls[j].acts.drop_last();
    crate::gone_said::lemma_untold(h, e, run[i].hist.len() as int);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    assert(run[p].slots.contains_key(c)) by {
        assert(stays(run, c, p, i));
    }
    lemma_view_time(h, cfg, run, units, p, c, j, e, v);
    let a = led_of(run, units, p).0.ls[j].acts;
    if run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed {
        lemma_period_over(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
        lemma_why_not(h, run, units, a, e, i, c, p, run[i].hist.len() as int);
    } else {
        crate::gone_woken::lemma_shut_at(h, cfg, run, units, ts, p, c, j);
        lemma_hist_on(h, cfg, run, units, p, i);
        crate::gone_woken::lemma_view_on(h, cfg, run, units, p, j, ls[j].acts, run[i].hist.len() as int);
    }
}

/// None of the other ways a state goes is in view `p`'s acts, where none is in the whole acts `e`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_why_not(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, a: Seq<Act>, e: Seq<Act>, i: int, c: ConnId, p: int, at: int)
    requires
        asked_ever(h, a) ==> asked_ever(h, e),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) <= count_of(pkts(h, e), k),
        !end_told(h, e, at) && !asked_ever(h, e),
        stays(run, c, p, i),
        p <= i,
        !exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
    ensures
        !(exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)),
        !asked_ever(h, a),
        !(exists|m: int| #[trigger] timed_slot(run, units, m, p, c)),
{
    if exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k) {
        let k = choose|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k);
        lemma_spent_told(h, e, at, k);
    }
    if exists|m: int| #[trigger] timed_slot(run, units, m, p, c) {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, p, c);
        assert(stays(run, c, m, i)) by {
            assert forall|t: int| m <= t <= i implies (#[trigger] run[t]).slots.contains_key(c) by {
                if t <= p {
                    assert(stays(run, c, m, p));
                } else {
                    assert(stays(run, c, p, i));
                }
            }
        }
        assert(timed_slot(run, units, m, i, c));
    }
}

/// A view that found slot `c` held back, and had seen the history up to the read `h[k]`: the read's own view, where the close was found
/// held back before it, or else the earlier one `p0`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_early_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, p0: int, p: int, k: int, s: int, v: int) -> (q: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= p0 < i,
        stays(run, c, p0, i),
        holds_back(run[p0], units[p0], c),
        0 <= p < units.len(),
        units[p] == (Unit::Observe { e: h[k] }),
        h[k] is Clock,
        run[p].hist.len() == k < run[i].hist.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
        0 <= v < ls[j].acts.drop_last().len(),
        whole_of(run, units, p)[j] == ls[j].acts.drop_last().take(v),
        time_of(h, ls[j].acts.drop_last().take(v)) < time_of(h, ls[j].acts.drop_last().take(s + 1)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(s + 1), false),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int, s),
        !token_came(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        0 <= q < units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        k <= run[q].hist.len(),
{
    hide(server_ok_run);
    let (z, e) = (ls[j], ls[j].acts.drop_last());
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_run_len(h, cfg, run, units);
    if p <= p0 {
        assert(run[p].hist.len() <= run[p0].hist.len()) by {
            lemma_hist_on(h, cfg, run, units, p, p0);
        }
        lemma_who_back(h, cfg, run, units, p0, i, c);
        assert(run[p0].slots.contains_key(c));
        p0
    } else {
        assert(p < i) by {
            if p >= i {
                lemma_hist_on(h, cfg, run, units, i, p);
            }
        }
        crate::gone_woken::lemma_slot_before(h, cfg, run, units, p, i, c, j);
        assert(stays(run, c, p0, p)) by {
            assert forall|m: int| p0 <= m <= p implies (#[trigger] run[m]).slots.contains_key(c) by {
                assert(stays(run, c, p0, i));
            }
        }
        assert(run[p].slots.contains_key(c)) by {
            assert(stays(run, c, p, i));
        }
        assert(!(run[p0].slots[c].q.h3s.conn.v_phase_spec() is Open));
        crate::gone_tls::lemma_shut_log(h, cfg, run, units, p0, p, c);
        if !holds_back(run[p], units[p], c) {
            lemma_early_shown(h, cfg, run, units, ts, ls, j, x, i, c, p, k, s, v);
            assert(false);
        }
        p
    }
}

/// The close did not fit: of the slot `c` that was dropped at view `i`, held back at view `p0`, and of the clock read `e[v]`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_early_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, p0: int, i: int,
    c: ConnId, j: int, x: Addr, s: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        0 <= p0 < i,
        stays(run, c, p0, i),
        holds_back(run[p0], units[p0], c),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int, s),
        !token_came(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !validated(h, ls[j].acts.drop_last(), x),
        timely_since(h, cfg, ls[j], ls[j].acts.drop_last(), s, v, x),
        !exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t as nat, x),
{
    hide(server_ok_run);
    let (z, e) = (ls[j], ls[j].acts.drop_last());
    let n = units.len() as int;
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_in_world(h, cfg, run, units, i, c);
    assert(0 <= j < ts.len()) by {
        crate::waited_lives::lemma_life_kept(h, cfg, run, units, i, n, j);
    }
    lemma_run_len(h, cfg, run, units);
    let k = e[v]->Tick_at;
    assert(z.acts[v] == e[v]);
    let p = crate::slept::lemma_read_unit(h, cfg, run, units, n, j, v, k);
    assert(z.acts.take(v) =~= e.take(v));
    assert(e.contains(Act::Tick { at: k }));
    crate::gone_woken::lemma_read_before(h, cfg, run, units, ts, i, j, e, k);
    let q = lemma_early_view(h, cfg, run, units, ts, ls, j, x, i, c, p0, p, k, s, v);
    lemma_unfit_told(h, cfg, run, units, ts, ls, q, i, c, j, x, k);
}

} // verus!
