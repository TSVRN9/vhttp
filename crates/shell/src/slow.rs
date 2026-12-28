//! `master::hs_given_up` of the server's own lives: a due timer is served within the round (`waits::lemma_wait_timer`), and until it is, the
//! connection that does something of an open one later was open, its handshake not complete, its deadline passed, so the slot's timer due.
//! And `master::woken_to_shake`: such a connection's timer was in the index when the wait began.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_fired::{lemma_viewed_seen, lemma_viewed_told, view_good};
use crate::home_rtt::*;
use crate::home_tally::lemma_app_told;
use crate::lives::*;
use crate::master::*;
use crate::idled::{idled_at, lemma_idled};
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use crate::fair::*;
#[cfg(verus_keep_ghost)]
use crate::moves::*;
#[cfg(verus_keep_ghost)]
use crate::named::{later, lemma_later};
#[cfg(verus_keep_ghost)]
use crate::soon::{lemma_clock_unit, lemma_hist_kept};
#[cfg(verus_keep_ghost)]
use crate::units::slot_due;
#[cfg(verus_keep_ghost)]
use crate::waits::*;
#[cfg(verus_keep_ghost)]
use crate::wake::{armed, timer_of};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
use quic::payload::PacketKind;
use quic::route::{ConnId, MAX_CONNS};

verus! {

/// Each clock read with a lucky turn is a step's, and that step's turn had no bad draw.
proof fn lemma_lucky(r: Run, h: Seq<Ev>, ls: Seq<Life>, m: int, n: int, x: int, y: int)
    requires
        over_all(r, h),
        bad_known(r, h, ls),
        0 <= m <= n < clocks(h).len(),
        reads_at(r, x) && pos(r, x) == clocks(h)[m],
        reads_at(r, y) && pos(r, y) == clocks(h)[n],
    ensures
        x <= y,
        lucky_turns(h, ls, m, n) + bad_draws(r, x, y) <= y - x,
    decreases n - m,
{
    let c = clocks(h);
    lemma_clocks(h);
    lemma_step_order(r, h, x, y);
    lemma_step_order(r, h, y, x);
    if m < n {
        let s = lemma_clock_step(r, h, c[n - 1]);
        lemma_step_order(r, h, s, y);
        lemma_lucky(r, h, ls, m, n - 1, x, s);
        lemma_split(r, x, s, y);
        lemma_split(r, s, s + 1, y);
        lemma_bad_span(r, s + 1, y);
        lemma_step_in(r, h, s);
        reveal_with_fuel(bad_draws, 2);
        if is_turn(r, s) && bad_draw(r.views[s], r.views[s + 1]) {
            reveal(bad_known);
            assert(unlucky(h, ls, c[n - 1] + 1));
            assert(c[n - 1] + 1 < c[n]);
            assert(!lucky_turn(h, ls, n - 1));
        }
    }
}

proof fn lemma_bad_span(r: Run, m: int, n: int)
    requires
        m <= n,
    ensures
        bad_draws(r, m, n) <= turns(r, m, n) <= n - m,
    decreases n - m,
{
    if m < n {
        lemma_bad_span(r, m + 1, n);
    }
}

/// A list with a tick ends no earlier than it, if its ticks rise.
proof fn lemma_last_tick(a: Seq<Act>, p: int)
    requires
        0 <= p < a.len(),
        a[p] is Tick,
        forall|i: int, k: int| 0 <= i < k < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[k]) matches Act::Tick {
            at: b,
        } ==> at < b)),
    ensures
        last_tick(a) matches Some(t) && a[p]->Tick_at <= t,
    decreases a.len(),
{
    let z = a.len() - 1;
    if a.last() is Tick {
        if p < z {
            assert(a[p] is Tick && a[z] is Tick);
        }
    } else {
        let b = a.drop_last();
        assert(b[p] == a[p]);
        assert forall|i: int, k: int| 0 <= i < k < b.len() implies ((#[trigger] b[i]) matches Act::Tick { at } ==> ((#[trigger] b[k]) matches Act::Tick {
            at: d,
        } ==> at < d)) by {
            assert(b[i] == a[i] && b[k] == a[k]);
        }
        lemma_last_tick(b, p);
    }
}

/// A life with a tick at `h[t]` and an act after it that is no `Gone` has the tick of every clock read from its birth to `h[t]`,
/// each before that one.
proof fn lemma_ticked_to(h: Seq<Ev>, l: Life, p: int, i: int, at: int) -> (q: int)
    requires
        life_timed(h, l),
        0 <= p < i < l.acts.len(),
        l.acts[p] is Tick,
        live_act(l.acts[i]),
        born(l) < at <= l.acts[p]->Tick_at,
        at < h.len() && h[at] is Clock,
    ensures
        0 <= q <= p,
        l.acts[q] == (Act::Tick { at }),
        until_tick(l, at) == Some(l.acts.take(q)),
{
    if until_tick(l, at) is None {
        assert(before_gone(l) matches Some(b) && b < at);
        lemma_last_tick(l.acts, p);
        assert(false);
    }
    let q = choose|q: int| 0 <= q < l.acts.len() && l.acts[q] == (Act::Tick { at });
    assert(until_tick(l, at) == Some(l.acts.take(q)));
    if q > p {
        assert(l.acts[p] is Tick && l.acts[q] is Tick);
    }
    q
}

/// The unit of the clock read of a step is the one the whole life's tick is of.
proof fn lemma_read_here(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, s: int, q: int)
    requires
        server_ok_run(h, cfg, t.run, t.units),
        woven_at_ok(t),
        t.r.ts.len() + 1 == t.r.views.len(),
        reads_at(t.r, s),
        pos(t.r, s) > 0,
        0 <= j < led_of(t.run, t.units, t.units.len() as int).0.ls.len(),
        0 <= q < whole_of(t.run, t.units, t.units.len() as int)[j].len(),
        whole_of(t.run, t.units, t.units.len() as int)[j][q] == (Act::Tick { at: pos(t.r, s) }),
    ensures
        0 <= t.at[s] < t.units.len(),
        t.run[t.at[s]] == t.r.views[s],
        whole_of(t.run, t.units, t.at[s])[j] == whole_of(t.run, t.units, t.units.len() as int)[j].take(q),
{
    hide(server_ok_run);
    let (run, units, n, at) = (t.run, t.units, t.units.len() as int, pos(t.r, s));
    lemma_clock_unit(t, h, cfg, s);
    let a = t.at[s];
    assert(run[a] == t.r.views[s] && 0 <= a < run.len()) by {
        reveal(woven_at_ok);
    }
    let k = lemma_read_unit(h, cfg, run, units, n, j, q, at);
    assert(k < a ==> false) by {
        if k < a {
            lemma_run_unit(h, cfg, run, units, k);
            assert(run[k + 1].hist == run[k].hist.push(h[at]));
            lemma_hist_kept(h, cfg, run, units, k + 1, a);
        }
    }
    assert(a < k ==> false) by {
        if a < k {
            lemma_run_unit(h, cfg, run, units, a);
            let e = units[a]->Observe_e;
            assert(run[a + 1].hist == run[a].hist.push(e));
            lemma_hist_kept(h, cfg, run, units, a + 1, k);
        }
    }
}

/// **A due timer.** At view `k`, slot `c` of life `j`, which had done the first `q` of its acts, has its handshake's timer due if life `j`
/// does something of an open connection later and had never completed its handshake, and the deadline has passed.
#[verifier::spinoff_prover]
proof fn lemma_shaking_due(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, k: int, j: int, c: ConnId, q: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        leads(run, units, k, c, j),
        view_sound(run[k]),
        tps_as(led_of(run, units, k).0, ms),
        0 <= j < ms.len(),
        ms[j].acts == whole_of(run, units, units.len() as int)[j],
        whole_of(run, units, k)[j] == ms[j].acts.take(q),
        0 < q <= i < ms[j].acts.len(),
        live_act(ms[j].acts[i]),
        unshaken(h, cfg, ms[j], i),
        hs_deadline(time_of(h, ms[j].acts.take(1))) <= run[k].last_now,
    ensures
        slot_due(run[k], c, run[k].last_now),
{
    hide(server_ok_run);
    let (n, v, w) = (units.len() as int, run[k], led_of(run, units, k).0);
    let l = ms[j];
    let a = l.acts.take(q);
    let g = whole_of(run, units, n)[j];
    assert(v.slots.contains_key(c) && w.who.contains_key(c) && w.who[c] == j);
    // the connection is open: what comes later only an open one does
    assert(live_act(g[i]) && a.len() == q);
    assert(works_on(g, q));
    lemma_open_then(h, cfg, run, units, k, j);
    let e = choose|e: ConnId| #[trigger] w.who.contains_key(e) && w.who[e] == j && v.slots[e].q.h3s.conn.v_phase_spec() is Open;
    lemma_viewed_seen(h, cfg, run, units, k);
    assert(world_ok(v, w)) by {
        reveal(view_good);
    }
    assert(w.who.dom().contains(e));
    assert(leads(run, units, k, e, j));
    lemma_same_slot(h, cfg, run, units, k, k, c, e, j);
    let s = v.slots[c];
    let z = s.q.h3s.conn;
    // and its handshake is not complete
    lemma_viewed_told(h, cfg, ms, run, units, k, c);
    assert(!(s.q.tls.hs.phase is Complete)) by {
        let fs = whole_of(run, units, k);
        assert(view_good(h, cfg, v, w, fs));
        reveal(view_good);
        assert(w.ls[j].tp == ms[j].tp);
        lemma_app_told(h, cfg, l, v, w, fs, c);
        assert(!hs_complete(h, cfg, l, l.acts.take(q)));
    }
    assert(crate::dropped::slot_sound(s.q)) by {
        reveal(crate::dropped::slots_sound);
    }
    lemma_sound_told(s.q);
    lemma_slot_from(h, cfg, run, units, k, c);
    lemma_read_times(h, cfg, run, units, k, c);
    assert(s.started == time_of(h, a.take(1))) by {
        reveal(times_seen);
    }
    assert(a.take(1) =~= l.acts.take(1));
    lemma_unfold_v_hs_term(z);
    lemma_unfold_v_hs_dl_spec(z);
    lemma_unfold_v_live(z, PacketKind::OneRtt);
    assert(z.v_hs_term() == Some(hs_deadline(s.started)));
    assert(armed(v, c));
    lemma_unfold_v_phase_spec(z);
    lemma_unfold_v_timers_cover(z, timer_of(v, c));
}

/// ... so `MAX_CONNS` turns with a good draw do not pass while it goes on so.
#[verifier::spinoff_prover]
proof fn lemma_hs_given_up_at(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, m: int, n: int, p: int, i: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        one_clock(h),
        0 <= j < ms.len(),
        0 <= p < i < ms[j].acts.len(),
        0 <= m <= n < clocks(h).len(),
        born(ms[j]) < clocks(h)[m],
        ev_now(h[clocks(h)[m]]) >= hs_deadline(time_of(h, ms[j].acts.take(1))),
        ms[j].acts[p] == (Act::Tick { at: clocks(h)[n] }),
        live_act(ms[j].acts[i]),
        unshaken(h, cfg, ms[j], i),
    ensures
        lucky_turns(h, ms, m, n) <= slow_turns(),
{
    hide(server_ok_run);
    if lucky_turns(h, ms, m, n) > slow_turns() {
        let (r, run, units, ck) = (t.r, t.run, t.units, clocks(h));
        let (nu, l) = (units.len() as int, ms[j]);
        reveal(told_ok);
        assert(over_all(r, h) && asides_few(r.ts) && server_ok_run(h, cfg, run, units) && woven_at_ok(t));
        assert(life_timed(h, l));
        assert(r.views.len() == r.ts.len() + 1 && run_fair(r) && timers_looked(r)) by {
            reveal(over_all);
        }
        lemma_run_len(h, cfg, run, units);
        lemma_clocks(h);
        assert(m < n);
        let x = lemma_clock_step(r, h, ck[m]);
        let y = lemma_clock_step(r, h, ck[n]);
        lemma_step_order(r, h, y, x);
        lemma_step_order(r, h, x, y);
        assert(ck[m] < ck[n]);
        lemma_bad_known(t, h, cfg, ls, ms);
        lemma_lucky(r, h, ms, m, n, x, y);
        lemma_asides_in(r, x, y);
        lemma_split(r, x, x + 1, y);
        lemma_bad_span(r, x, x + 1);
        assert(turns(r, x + 1, y) >= MAX_CONNS + bad_draws(r, x + 1, y));
        // the clock is not at its end
        assert(ev_now(h[ck[n]]) < u64::MAX) by {
            lemma_step_in(r, h, 0);
            assert(h[0] is Start) by {
                reveal(over_all);
                reveal(run_in);
                reveal(just_booted);
                assert(prefix_of(r.views[0].hist, h));
                assert(h.take(r.views[0].hist.len() as int)[0] == h[0]);
            }
            lemma_clock_ends(h, ck[n]);
            assert(tick_of(h, ck[n]) == ck[n]);
        }
        lemma_step_in(r, h, y);
        lemma_clock_up(r, y, y + 1);
        // so one view since has no timer due for the slot
        lemma_step_in(r, h, x);
        assert(until_tick(l, pos(r, y)) is Some) by {
            assert(ticked(l, ck[n]));
        }
        let c = lemma_slot_one(t, h, cfg, ls, ms, j, y);
        lemma_wait_timer(r, x + 1, y, c);
        let k = choose|k: int| x + 1 <= k <= y && !slot_due(#[trigger] r.views[k], c, r.views[k].last_now);
        let s = lemma_next_read(r, h, k, y);
        lemma_step_order(r, h, s, x);
        lemma_step_order(r, h, y, s);
        lemma_step_in(r, h, s);
        assert(ck[m] < pos(r, s) <= ck[n]);
        let q = lemma_ticked_to(h, l, p, i, pos(r, s));
        let c2 = lemma_slot_one(t, h, cfg, ls, ms, j, s);
        lemma_slot_stays(t, h, cfg, ls, ms, j, s, y, c2, c);
        // the deadline has passed there
        lemma_clock_up(r, x + 1, s);
        assert(leads(run, units, t.at[s], c, j));
        assert(lives_are(run, units, ls));
        assert(led_of(run, units, nu).0.ls == ls) by {
            reveal(lives_are);
        }
        assert(ls.len() == ms.len());
        assert(l.acts == whole_of(run, units, nu)[j]);
        assert(l.acts[q] == (Act::Tick { at: pos(r, s) }));
        lemma_read_here(t, h, cfg, ls, j, s, q);
        let a = t.at[s];
        assert(tps_as(led_of(run, units, a).0, ms)) by {
            lemma_later(h, cfg, run, units, a, nu);
            reveal(later);
            let w = led_of(run, units, a).0;
            assert forall|e: int| 0 <= e < w.ls.len() implies (#[trigger] w.ls[e]).tp == ms[e].tp by {
                assert(life_grows(w.ls[e], ls[e]));
            }
        }
        assert(view_sound(r.views[s])) by {
            reveal(over_all);
        }
        lemma_has_acts(h, cfg, run, units, a, j, c);
        assert(q > 0);
        lemma_shaking_due(h, cfg, run, units, ms, a, j, c, q, i);
        assert(false);
    }
}

/// A slot's life has done something.
#[verifier::spinoff_prover]
proof fn lemma_has_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        leads(run, units, k, c, j),
    ensures
        whole_of(run, units, k)[j].len() > 0,
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_viewed_seen(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(world_ok(run[k], w)) by {
        reveal(view_good);
    }
    let (f, a) = (whole_of(run, units, k)[j], w.ls[j].acts);
    assert(crate::lives::ticks_ok(run[k].hist, w.ls[j]));
    assert(strip(f) == strip(a) && starts(f)) by {
        reveal(wholes);
    }
    assert(starts(a));
    lemma_strip_len(a);
    lemma_strip_len(f);
}

/// **The clause over the lives**, of the server's own run and schedule.
pub proof fn lemma_hs_given_up(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        one_clock(h),
        0 <= j < ms.len(),
    ensures
        hs_given_up(h, cfg, ms, j),
{
    let (l, c) = (ms[j], clocks(h));
    assert forall|m: int, n: int, p: int, i: int| #![trigger c[m], c[n], l.acts[p], l.acts[i]]
        0 <= p < i < l.acts.len() && 0 <= m <= n < c.len() && born(l) < c[m] && ev_now(h[c[m]]) >= hs_deadline(time_of(h, l.acts.take(1)))
            && l.acts[p] == (Act::Tick { at: c[n] }) && live_act(l.acts[i]) && unshaken(h, cfg, l, i) implies lucky_turns(h, ms, m, n)
            <= slow_turns() by {
        lemma_hs_given_up_at(t, h, cfg, ls, ms, j, m, n, p, i);
    }
    reveal(hs_given_up);
}

/// The wait that unit `k`'s clock read ended, of life `j`, which had done the first `q` of its acts: it works on later and had never
/// completed its handshake, so its connection was open then and the wait was to end by its deadline.
#[verifier::spinoff_prover]
proof fn lemma_shaking_wait(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, k: int, j: int, q: int, until: Option<u64>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] matches Unit::Observe { e } && (e matches Ev::Clock { slept, .. } && slept == Some(until)),
        0 <= j < led_of(run, units, k).0.ls.len(),
        led(led_of(run, units, k).0, j),
        tps_as(led_of(run, units, k).0, ms),
        0 <= j < ms.len(),
        0 <= q <= ms[j].acts.len(),
        whole_of(run, units, k)[j] == ms[j].acts.take(q),
        works_on(whole_of(run, units, units.len() as int)[j], q),
        unshaken(h, cfg, ms[j], q),
    ensures
        until matches Some(u) && u <= hs_deadline(time_of(h, ms[j].acts.take(q).take(1))),
        time_of(h, ms[j].acts.take(q)) < hs_deadline(time_of(h, ms[j].acts.take(q).take(1))),
{
    hide(server_ok_run);
    let (v, w) = (run[k], led_of(run, units, k).0);
    let l = ms[j];
    let a = l.acts.take(q);
    assert(a.len() == q);
    lemma_open_then(h, cfg, run, units, k, j);
    let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && v.slots[c].q.h3s.conn.v_phase_spec() is Open;
    lemma_read_state(h, cfg, run, units, k, c, until);
    assert(leads(run, units, k, c, j));
    lemma_has_acts(h, cfg, run, units, k, j, c);
    let s = v.slots[c];
    let z = s.q.h3s.conn;
    lemma_viewed_seen(h, cfg, run, units, k);
    lemma_viewed_told(h, cfg, ms, run, units, k, c);
    assert(!(s.q.tls.hs.phase is Complete)) by {
        let fs = whole_of(run, units, k);
        assert(view_good(h, cfg, v, w, fs));
        reveal(view_good);
        assert(w.ls[j].tp == ms[j].tp);
        lemma_app_told(h, cfg, l, v, w, fs, c);
        assert(!hs_complete(h, cfg, l, l.acts.take(q)));
    }
    lemma_sound_told(s.q);
    lemma_read_times(h, cfg, run, units, k, c);
    assert(s.started == time_of(h, a.take(1))) by {
        reveal(times_seen);
    }
    lemma_read_now(h, cfg, run, units, k, c);
    assert(crate::requests::at_rest(v)) by {
        reveal(crate::settled::clocked_ok);
    }
    assert(!crate::units::timer_due(v, v.last_now));
    lemma_slot_set(v, c, until);
    lemma_unfold_v_hs_term(z);
    lemma_unfold_v_hs_dl_spec(z);
    lemma_unfold_v_live(z, PacketKind::OneRtt);
}

/// The time of the acts of an open connection's life is that of the view's last clock read, recovery's acts or not.
#[verifier::spinoff_prover]
proof fn lemma_read_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
    ensures
        time_of(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == run[k].last_now,
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    lemma_idled(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_viewed_seen(h, cfg, run, units, k);
    assert(world_ok(run[k], w)) by {
        reveal(view_good);
    }
    let (f, b) = (whole_of(run, units, k)[j], w.ls[j].acts);
    assert(crate::lives::ticks_ok(run[k].hist, w.ls[j]));
    assert(strip(f) == strip(b) && starts(f)) by {
        reveal(wholes);
    }
    assert(starts(b));
    lemma_blind(h, f);
    lemma_blind(h, b);
    assert(time_of(h, b) == run[k].last_now) by {
        reveal(idled_at);
    }
}

/// **`woken_to_shake` over the lives.**
pub proof fn lemma_woken_to_shake(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        0 <= j < ms.len(),
    ensures
        woken_to_shake(h, cfg, ms[j]),
{
    hide(server_ok_run);
    let (n, l) = (units.len() as int, ms[j]);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(l.acts == whole_of(run, units, n)[j]);
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at) matches Some(
        a,
    ) ==> works_on(l.acts, a.len() as int) && unshaken(h, cfg, l, a.len() as int) ==> (until matches Some(u) && u <= hs_deadline(
        time_of(h, a.take(1)),
    )) && time_of(h, a) < hs_deadline(time_of(h, a.take(1))))) by {
        if let Ev::Clock { slept: Some(until), .. } = h[at] {
            if until_tick(l, at) is Some {
                let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at });
                let a = l.acts.take(i);
                assert(until_tick(l, at) == Some(a));
                if works_on(l.acts, a.len() as int) && unshaken(h, cfg, l, a.len() as int) {
                    let k = lemma_read_unit(h, cfg, run, units, n, j, i, at);
                    assert(tps_as(led_of(run, units, k).0, ms)) by {
                        lemma_later(h, cfg, run, units, k, n);
                        reveal(later);
                        let w = led_of(run, units, k).0;
                        assert forall|e: int| 0 <= e < w.ls.len() implies (#[trigger] w.ls[e]).tp == ms[e].tp by {
                            assert(life_grows(w.ls[e], ls[e]));
                        }
                    }
                    lemma_shaking_wait(h, cfg, run, units, ms, k, j, i, until);
                }
            }
        }
    }
    reveal(woken_to_shake);
}

} // verus!
