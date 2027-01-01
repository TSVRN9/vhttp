//! `Duty::Wake` where a `Read` shows the end after a clock read with nothing heard since: HTTP/3 went on in a later turn with bytes that
//! had come earlier (the backlog), whatever was sent in between. The unit that ended the connection took nothing in, so it left three
//! PTOs of the state it found, which the acts up to the `Read` say no less of, and from its own clock read, which is none after theirs.
//! Only for a connection whose close the server had to make, or that has none: a send restarts nothing. Part of what
//! `uses_rest::lives_asleep_rest` asked (rows owes-lift, moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::alike;
use crate::ended_arms::{unended_left};
use crate::ended_took::{lemma_open_before, lemma_rest, lemma_took_alike, lemma_took_not_before, lemma_took_places};
use crate::exact::*;
use crate::gone::*;
use crate::gone_early::lemma_end_deadline;
use crate::gone_first::lemma_log_dgram;
use crate::gone_idle::{clocked, lemma_time_on};
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_took::lemma_longest_first;
use crate::gone_wake::*;
use crate::h3_told::is_said;
use crate::home::*;
use crate::home_run::sent_or_said;
use crate::still::{all_within, lemma_folds_then, within};
use crate::fair::view_sound;
use crate::moves::*;
use crate::took_read::lemma_home_till;
use crate::cut_run::cut;
use crate::home_unit::hears;
use crate::shut_silent::{lemma_readless_upto, readless};
use crate::slept::{lemma_went_on, lemma_went_unit};
use quictls::ends::ended_in;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::resting::lemma_run_len;
use crate::strip::*;
use crate::theorem::*;
use crate::took_read::lemma_calm_pto;
use crate::took_run::{cut_at, lemma_cut_at};
use crate::turn_lives::leads;
use crate::uses_drain::{left_in_time, lemma_drain_timer, lemma_wake_none};
use crate::uses_ended::*;
use crate::uses_took::ended_first_at;
use crate::uses_wake::lemma_one_path;
use crate::wake::{armed, timer_of};
use crate::woven::*;
use crate::wrote::lemma_led_heard;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::datagram::PathId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::route::ConnId;

verus! {

/// Act `t`, a `Read`, is the first that shows the end; the clock read `a[k]` came before it and nothing was heard from then on. Nothing
/// had shown the end by `k`, and no close of ours had gone by then.
pub open spec fn shut_since(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, t: int) -> bool {
    &&& 0 < k < t < a.len() && a[0] is Opened && a[k] is Tick && a[t] is Read
    &&& forall|i: int| k <= i < a.len() ==> !heard_act(#[trigger] a[i])
    &&& closed_by_us(g, a.take(k)) is None && unended_left(g, cfg, l, a, k)
    &&& ended_first_at(g, cfg, l, a, k, t)
    &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, l, a.take(t + 1))
}

/// By the acts until the clock read `h[n]` the client stayed at one address, and a `Read` showed the end in a turn that took nothing in.
pub open spec fn shut_later(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)) && exists|k: int, t: int| #[trigger] shut_since(
        h.take(n), cfg, l, a, k, t)
}

/// What the sequences say: the life's `a` until the clock read and view's `b`, and those the ending unit found, `f` and `b0`.
#[verifier::opaque]
pub open spec fn late_seq(a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b0: Seq<Act>, kb: int, p: int, q: int) -> bool {
    &&& 0 < kb < b0.len() && kb < b.len() && b[kb] is Tick && b0.is_prefix_of(b)
    &&& 0 < p < q < a.len() && a[0] is Opened && a[p] is Tick && a[q] is Read && strip(b.take(kb)) == strip(a.take(p))
    &&& forall|v: int| p <= v < a.len() ==> !heard_act(#[trigger] a[v])
    &&& f.is_prefix_of(a) && f.len() <= q && starts(a) && starts(f) && starts(b0) && strip(f) == strip(b0)
}

proof fn lemma_late_seq(a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b0: Seq<Act>, kb: int, p: int, q: int)
    requires
        0 < kb < b0.len() && kb < b.len() && b[kb] is Tick && b0.is_prefix_of(b),
        0 < p < q < a.len() && a[0] is Opened && a[p] is Tick && a[q] is Read && strip(b.take(kb)) == strip(a.take(p)),
        forall|v: int| p <= v < a.len() ==> !heard_act(#[trigger] a[v]),
        f.is_prefix_of(a) && f.len() <= q && starts(a) && starts(f) && starts(b) && strip(f) == strip(b0),
    ensures
        late_seq(a, b, f, b0, kb, p, q),
{
    assert(b0[0] == b[0]);
    reveal(late_seq);
}

/// The same places among the acts `b`, which differ from `a` in loss recovery's alone.
proof fn lemma_since_places(a: Seq<Act>, b: Seq<Act>, k: int, t: int) -> (kn: (int, int))
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        0 < k < t < a.len(),
        a[0] is Opened && a[k] is Tick && a[t] is Read,
        forall|i: int| k <= i < a.len() ==> !heard_act(#[trigger] a[i]),
    ensures
        ({
            let (kb, n) = kn;
            &&& 0 < kb < n < b.len() && b[0] is Opened && b[kb] is Tick && b[n] is Read && blank(b[n]) == blank(a[t])
            &&& strip(b.take(kb)) == strip(a.take(k)) && strip(b.take(n)) == strip(a.take(t))
            &&& forall|i: int| kb <= i < b.len() ==> !heard_act(#[trigger] b[i])
        }),
{
    let z = lemma_place(b, a, 0);
    assert(z == 0) by {
        lemma_strip_len(a.take(0));
        if z > 0 {
            lemma_strip_take(b, 0, z);
            assert(b.take(0) =~= Seq::<Act>::empty());
            lemma_strip_take(a, 0, 0);
            assert(a.take(0) =~= Seq::<Act>::empty());
            assert(!is_rec(b[0]));
        }
    }
    let kb = lemma_place(b, a, k);
    let n = lemma_place(b, a, t);
    lemma_place_order(b, a, k, t, kb, n);
    lemma_place_order(b, a, 0, k, z, kb);
    assert forall|i: int| kb <= i < b.len() implies !heard_act(#[trigger] b[i]) by {
        if heard_act(b[i]) {
            let p = lemma_place(a, b, i);
            assert(heard_act(a[p]));
            if i > kb {
                lemma_place_order(a, b, kb, i, k, p);
            } else {
                assert(false);
            }
        }
    }
    (kb, n)
}

/// A connection born shut has no clock read among its acts.
#[verifier::spinoff_prover]
proof fn lemma_born_no_tick(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, kb: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, i).0.ls[j].acts.len() > 0 && led_of(run, units, i).0.ls[j].acts[0] is Opened,
        0 <= kb < led_of(run, units, m + 1).0.ls[j].acts.len(),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, i).0.ls[j].acts[kb] is Tick,
    ensures
        false,
{
    hide(server_ok_run);
    let ss = lemma_born_shut(h, cfg, run, units, m, i, c, 0);
    let log = run[m + 1].slots[c].q.log;
    let (at, r) = (run[m].hist.len() as int, draw_ix(run[m].hist));
    let ys = log_acts(log, 1, log.len() as int, at, r, 0);
    lemma_log_dgram(log, 1, log.len() as int, at, r, 0);
    assert((ys + ss)[kb] == led_of(run, units, i).0.ls[j].acts[kb]);
    if kb < ys.len() {
        assert(!(ys[kb] is Tick));
    } else {
        assert(is_said(ss[kb - ys.len()]));
    }
}

/// The acts `b1` are `a0`, some that read no clock, and some sent or said; they stand first in `b`, which has a clock read at `kb` and
/// nothing heard from there on. So the clock read is among `a0`, and nothing is heard after them.
#[verifier::spinoff_prover]
proof fn lemma_late_tail(a0: Seq<Act>, b1: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, kb: int)
    requires
        a0.is_prefix_of(b1) && b1.is_prefix_of(b),
        b1.skip(a0.len() as int) == ys + ss,
        forall|v: int| 0 <= v < ys.len() ==> !(#[trigger] ys[v] is Tick),
        forall|v: int| 0 <= v < ss.len() ==> sent_or_said(#[trigger] ss[v]),
        0 <= kb < b1.len(),
        b[kb] is Tick,
        forall|v: int| kb <= v < b.len() ==> !heard_act(#[trigger] b[v]),
    ensures
        kb < a0.len(),
        forall|v: int| a0.len() <= v < b1.len() ==> !heard_act(#[trigger] b1[v]),
{
    let len = a0.len() as int;
    assert(b1.skip(len).len() == b1.len() - len);
    assert((ys + ss).len() == ys.len() + ss.len());
    assert forall|v: int| len <= v < b1.len() implies !(#[trigger] b1[v] is Tick) by {
        assert(b1.skip(len)[v - len] == b1[v]);
        let q = v - len;
        if q < ys.len() {
            assert((ys + ss)[q] == ys[q]);
        } else {
            assert((ys + ss)[q] == ss[q - ys.len()]);
            assert(sent_or_said(ss[q - ys.len()]));
        }
    }
    assert(b1[kb] == b[kb]);
    assert forall|v: int| len <= v < b1.len() implies !heard_act(#[trigger] b1[v]) by {
        assert(b1[v] == b[v]);
    }
}

/// The unit `m` that ended it, open before: the clock read at `kb` was made before it, so it took nothing in.
#[verifier::spinoff_prover]
proof fn lemma_late_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, kb: int, n: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        ({
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& 0 < kb < n < b.len() && b[0] is Opened && b[kb] is Tick && b[n] is Read
            &&& forall|v: int| kb <= v < b.len() ==> !heard_act(#[trigger] b[v])
        }),
    ensures
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        kb < led_of(run, units, m).0.ls[j].acts.len(),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c)),
{
    hide(server_ok_run);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let b = led_of(run, units, i).0.ls[j].acts;
    lemma_run_len(h, cfg, run, units);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    lemma_readless_upto(h, cfg, run, units, m + 1, i, c);
    let w1 = led_of(run, units, m + 1).0;
    let b1 = w1.ls[j].acts;
    assert(n < b1.len() && b[n] == b1[n] && b[kb] == b1[kb]) by {
        reveal(readless);
        if n >= b1.len() {
            assert(!(b[n] is Read));
        }
        assert(b.take(b1.len() as int)[n] == b1[n]);
        assert(b.take(b1.len() as int)[kb] == b1[kb]);
    }
    if !run[m].slots.contains_key(c) {
        lemma_born_no_tick(h, cfg, run, units, m, i, c, j, kb);
    }
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let w = led_of(run, units, m).0;
    lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_went_on(h, cfg, run, units, m);
    lemma_went_unit(h, old, u, new, w, led_of(run, units, m + 1).0);
    assert(old.hist.len() <= new.hist.len() && unit_turn(old, u)) by {
        reveal(crate::slept::went_on);
        reveal(crate::judged_run::unit_at);
    }
    assert(!(u is Observe));
    let r = lemma_unit_parts(h, old, u, new, w, w1, c, j);
    let (a0, len) = (w.ls[j].acts, w.ls[j].acts.len() as int);
    assert(forall|v: int| 0 <= v < r.0.len() ==> !(#[trigger] r.0[v] is Tick)) by {
        assert forall|v: int| 0 <= v < r.0.len() implies !(#[trigger] r.0[v] is Tick) by {
            assert(hears(old, u, new, c));
            let log = new.slots[c].q.log;
            lemma_log_dgram(log, old.slots[c].q.log.len() as int, log.len() as int, crate::gone_kept::heard_at(old, u, w, c), draw_ix(old.hist), a0.len());
        }
    }
    assert(b1.is_prefix_of(b)) by {
        reveal(readless);
    }
    lemma_late_tail(a0, b1, b, r.0, r.1, kb);
    lemma_unit_deaf(h, old, u, new, w, w1, c);
    lemma_unit_ended(old, u, new, c);
    m
}

/// Nothing had ended it by the `Read`.
#[verifier::spinoff_prover]
proof fn lemma_late_unended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int,
    kb: int, k: int, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        reads_heard(h, ms[j]),
        0 < kb < led_of(run, units, m).0.ls[j].acts.len(),
        kb < led_of(run, units, i).0.ls[j].acts.len(),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 < k < t < a.len() && strip(b.take(kb)) == strip(a.take(k))
            &&& closed_by_us(g, a.take(k)) is None
            &&& unended_left(g, cfg, ms[j], a, k)
            &&& ended_first_at(g, cfg, ms[j], a, k, t)
        }),
    ensures
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], t),
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (z, y) = (ms[j], led_of(run, units, m).0.ls[j].acts);
    lemma_open_before(h, cfg, run, units, ls, i, m, c, j);
    lemma_took_places(h, cfg, run, units, ls, i, m, j, kb);
    let (p, q) = (a.take(k), y.take(kb));
    assert(alike(z, ls[j], p, q)) by {
        lemma_took_alike(z, ls[j], a, b, y, k, kb);
    }
    assert(reads_heard(h, ls[j])) by {
        reveal(same_life);
        crate::blind::lemma_blind_heard(h, cfg, z, ls[j]);
    }
    lemma_rest(h, g, cfg, z, ls[j], a, y, k, kb);
    assert forall|e: int| 0 <= e <= t implies !ending(g, cfg, z, #[trigger] a.take(e)) by {
        if e <= k {
            assert(unended_upto(g, cfg, z, a, k));
        }
    }
}

/// The `Read` is past the acts the unit found: among them it would have ended the connection before that unit.
#[verifier::spinoff_prover]
proof fn lemma_late_past(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int,
    x: Addr, t: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 < t < a.len() && a[t] is Read
            &&& 0 < n < b.len() && b[n] is Read && blank(b[n]) == blank(a[t]) && strip(b.take(n)) == strip(a.take(t))
            &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, ms[j], a.take(t + 1))
        }),
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m)[j]);
            &&& f.is_prefix_of(a) && f.len() <= t && starts(f)
            &&& strip(f) == strip(led_of(run, units, m).0.ls[j].acts)
        }),
{
    hide(server_ok_run);
    let (a, b) = (whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (f, b0) = (whole_of(run, units, m)[j], led_of(run, units, m).0.ls[j].acts);
    if n < b0.len() {
        lemma_took_not_before(h, cfg, run, units, ls, ms, i, m, c, n, j, x, t);
    }
    lemma_wholes_upto(h, cfg, run, units, m, i);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    assert(j < whole_of(run, units, m).len() && strip(f) == strip(b0) && starts(f)) by {
        reveal(wholes);
    }
    assert(f.is_prefix_of(a));
    if t < f.len() {
        assert(a.take(f.len() as int) =~= f);
        assert(b.take(b0.len() as int) =~= b0);
        lemma_strip_take(a, t, f.len() as int);
        lemma_strip_take(b, b0.len() as int, n);
    }
}

/// What the unit `m` left: closing or draining with its timer three PTOs from its clock read, as long as its own acts say.
#[verifier::spinoff_prover]
proof fn lemma_late_state(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(g, cfg, run, units),
        run_ok(g, cfg, run, units),
        i == units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len() && j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(g, led_of(run, units, i).0, j, x),
        unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c)),
    ensures
        ({
            let (f, q) = (whole_of(run, units, m)[j], run[m + 1].slots[c].q.h3s.conn);
            &&& homebody(g, f, x) && time_of(g, f) == run[m].last_now
            &&& 3 * q.v_pto_spec() == kept_for(g, cfg, ms[j], f, false)
            &&& !(q.v_phase_spec() is Open)
            &&& q.v_phase_spec() is Closing || q.v_phase_spec() is Draining ==> q.lc.lc.deadline_spec() == Some(spec_sat_add(run[m].last_now, spec_sat3(q.v_pto_spec())))
        }),
{
    hide(server_ok_run);
    let (f, z) = (whole_of(run, units, m)[j], ms[j]);
    let (s0, s1) = (run[m].slots[c], run[m + 1].slots[c]);
    let now = run[m].last_now;
    crate::slept::lemma_stayed_at(g, cfg, run, units, ms, m, i, j, x);
    lemma_ender_read(g, cfg, run, units, ms, m, c, x, j, f);
    lemma_counts_told(g, cfg, z, f, s0, now, x);
    lemma_one_path(g, cfg, run, units, ms, i, m, c, 0, j, x);
    let timed = times_out(run[m], units[m], run[m + 1], c);
    lemma_ender_pto(g, cfg, run, units, z, f, m, c, timed, x);
    assert(ended_in(s0.q.h3s.conn, s1.q.h3s.conn, now, timed)) by {
        reveal(unit_ended);
    }
    lemma_end_deadline(s0.q.h3s.conn, s1.q.h3s.conn, now, timed);
    lemma_view_clock(g, cfg, run, units, m, c);
    assert(quic::api_spec::ld_run::clamped(now, s0.q.h3s.conn.now) == now) by {
        reveal(quic::api_spec::ld_run::clamped);
    }
}

/// The same of the whole run, cut at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_late_cut_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len() && j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c)),
    ensures
        ({
            let (g, f, q) = (run[i].hist, whole_of(run, units, m)[j], run[m + 1].slots[c].q.h3s.conn);
            &&& homebody(g, f, x) && time_of(g, f) == run[m].last_now
            &&& 3 * q.v_pto_spec() == kept_for(g, cfg, ms[j], f, false)
            &&& !(q.v_phase_spec() is Open)
            &&& q.v_phase_spec() is Closing || q.v_phase_spec() is Draining ==> q.lc.lc.deadline_spec() == Some(spec_sat_add(run[m].last_now, spec_sat3(q.v_pto_spec())))
        }),
{
    hide(server_ok_run);
    let g = run[i].hist;
    lemma_cut_at(h, cfg, run, units, ms, i, m, c, j, x);
    let (r2, u2) = cut(run, units, i);
    reveal(cut_at);
    lemma_late_state(g, cfg, r2, u2, ms, i, m, c, j, x);
}

/// The clock read at `k` is among the acts `f` that the unit found, which say what its own `b0` do.
#[verifier::spinoff_prover]
proof fn lemma_late_clock(a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b0: Seq<Act>, kb: int, k: int)
    requires
        f.is_prefix_of(a),
        b0.is_prefix_of(b),
        strip(f) == strip(b0),
        starts(f) && starts(b0) && starts(a),
        0 <= kb < b0.len() && b[kb] is Tick,
        0 <= k < a.len() && a[k] is Tick,
        strip(b.take(kb)) == strip(a.take(k)),
    ensures
        k < f.len(),
{
    let u = lemma_place(f, b0, kb);
    assert(b0[kb] == b[kb]);
    assert(b0.take(kb) =~= b.take(kb));
    assert(f[u] == a[u] && f.take(u) =~= a.take(u));
    if u < k {
        lemma_strip_take(a, u, k);
    } else if k < u {
        lemma_strip_take(a, k, u);
    }
}

/// A period from `now` that the acts until `t` say no less of ends in time.
#[verifier::spinoff_prover]
proof fn lemma_late_done(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, t: int, n: SpecQuicServer, now: u64)
    requires
        !(n.h3s.conn.v_phase_spec() is Open),
        3 * n.h3s.conn.v_pto_spec() <= ended_for(g, cfg, z, a.take(t + 1), true),
        now <= time_of(g, a.take(t + 1)),
        n.h3s.conn.v_phase_spec() is Closing || n.h3s.conn.v_phase_spec() is Draining ==> n.h3s.conn.lc.lc.deadline_spec() == Some(spec_sat_add(now, spec_sat3(
            n.h3s.conn.v_pto_spec()))),
    ensures
        left_in_time(g, cfg, z, a, t, n),
{
    reveal(left_in_time);
}

/// What the unit left, counted by the acts up to the `Read`.
#[verifier::spinoff_prover]
proof fn lemma_late_left(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b0: Seq<Act>, kb: int, p: int, q: int, x: Addr,
    now: u64, n: SpecQuicServer)
    requires
        one_clock(h),
        clocked(h, z),
        g.len() <= h.len() && g == h.take(g.len() as int),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        homebody(g, a, x),
        late_seq(a, b, f, b0, kb, p, q),
        homebody(g, f, x) && time_of(g, f) == now,
        3 * n.h3s.conn.v_pto_spec() == kept_for(g, cfg, z, f, false),
        !(n.h3s.conn.v_phase_spec() is Open),
        n.h3s.conn.v_phase_spec() is Closing || n.h3s.conn.v_phase_spec() is Draining ==> n.h3s.conn.lc.lc.deadline_spec() == Some(spec_sat_add(now, spec_sat3(
            n.h3s.conn.v_pto_spec()))),
    ensures
        left_in_time(g, cfg, z, a, q, n),
{
    reveal(late_seq);
    lemma_late_clock(a, b, f, b0, kb, p);
    lemma_late_kept(h, g, cfg, z, f, a, p, q, x, now, n.h3s.conn.v_pto_spec());
    lemma_late_done(g, cfg, z, a, q, n, now);
}

/// The acts `f` of which the first `k` and more are `a`'s, with nothing heard from `k` on: the period counted at the `Read` `a[t]` is no
/// shorter than theirs, and from no earlier a time.
#[verifier::spinoff_prover]
proof fn lemma_late_kept(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, f: Seq<Act>, a: Seq<Act>, k: int, t: int, x: Addr, now: u64, p: u64)
    requires
        one_clock(h),
        clocked(h, z),
        g.len() <= h.len() && g == h.take(g.len() as int),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        homebody(g, a, x),
        a[0] is Opened,
        f.is_prefix_of(a),
        0 < k < f.len() <= t < a.len(),
        a[t] is Read,
        forall|v: int| k <= v < a.len() ==> !heard_act(#[trigger] a[v]),
        3 * p == kept_for(g, cfg, z, f, false),
        time_of(g, f) == now,
    ensures
        3 * p <= ended_for(g, cfg, z, a.take(t + 1), true),
        now <= time_of(g, a.take(t + 1)),
{
    let d = a.take(t + 1);
    assert(homebody(g, d, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < d.len() implies home_act(g, #[trigger] d[v], x) by {
            assert(d[v] == a[v]);
        }
    }
    assert(d.take(f.len() as int) =~= f) by {
        assert(a.take(f.len() as int) =~= f);
    }
    assert forall|v: int| f.len() <= v < d.len() implies !((#[trigger] d[v]) is Opened) && !(d[v] is Tls) by {
        assert(!heard_act(a[v]));
    }
    assert(d[0] == a[0]);
    lemma_calm_pto(g, cfg, z, d, f.len() as int, x);
    assert(home_act(g, d[0], x)) by {
        reveal(homebody);
    }
    lemma_longest_first(g, cfg, z, d, d.len(), x);
    lemma_home_path(g, cfg, z, d, x);
    assert(d.last() == a[t]);
    assert(ended_for(g, cfg, z, d, true) == kept_for(g, cfg, z, d, true));
    assert(z.acts.take(f.len() as int) =~= f) by {
        assert(z.acts.take(a.len() as int) =~= a);
        assert(a.take(f.len() as int) =~= f);
    }
    assert(z.acts.take(t + 1) =~= d) by {
        assert(z.acts.take(a.len() as int) =~= a);
    }
    lemma_time_on(h, z, f.len() as int, t + 1);
    assert(all_within(f, g.len() as int) && all_within(d, g.len() as int)) by {
        assert forall|v: int| 0 <= v < d.len() implies within(#[trigger] d[v], g.len() as int) by {
            assert(d[v] == a[v]);
        }
        assert forall|v: int| 0 <= v < f.len() implies within(#[trigger] f[v], g.len() as int) by {
            assert(f[v] == a[v]);
        }
    }
    lemma_folds_then(h, g, cfg, z, f);
    lemma_folds_then(h, g, cfg, z, d);
}

/// Of view `i`: which unit ended it, and the clock read before that unit.
#[verifier::spinoff_prover]
proof fn lemma_late_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, a: Seq<Act>, p: int, q: int) -> (r: (int, int, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        ({
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& 0 < p < q < a.len() && a[0] is Opened && a[p] is Tick && a[q] is Read
            &&& forall|v: int| p <= v < a.len() ==> !heard_act(#[trigger] a[v])
        }),
    ensures
        ({
            let (m, kb, n) = r;
            let b = led_of(run, units, i).0.ls[j].acts;
            let b0 = led_of(run, units, m).0.ls[j].acts;
            &&& ends_unit(run, m, i, c)
            &&& run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c)
            &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j && 0 <= j < led_of(run, units, m).0.ls.len()
            &&& unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c))
            &&& 0 < kb < b0.len() && kb < n < b.len() && b[kb] is Tick && b0.is_prefix_of(b)
            &&& b[n] is Read && blank(b[n]) == blank(a[q])
            &&& strip(b.take(kb)) == strip(a.take(p)) && strip(b.take(n)) == strip(a.take(q))
        }),
{
    hide(server_ok_run);
    let (kb, n) = lemma_since_places(a, led_of(run, units, i).0.ls[j].acts, p, q);
    let m = lemma_late_unit(h, cfg, run, units, i, c, j, kb, n);
    (m, kb, n)
}

/// Nothing had ended it before the `Read`, which is past the acts that unit found.
#[verifier::spinoff_prover]
proof fn lemma_late_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int,
    x: Addr, kb: int, n: int, p: int, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            let b0 = led_of(run, units, m).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& shut_since(g, cfg, ms[j], a, p, q)
            &&& 0 < kb < b0.len() && kb < n < b.len() && b[kb] is Tick && b0.is_prefix_of(b)
            &&& b[n] is Read && blank(b[n]) == blank(a[q])
            &&& strip(b.take(kb)) == strip(a.take(p)) && strip(b.take(n)) == strip(a.take(q))
        }),
    ensures
        late_seq(whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts, whole_of(run, units, m)[j], led_of(run, units, m).0.ls[j].acts, kb, p, q),
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], q),
{
    hide(server_ok_run);
    let (a, b) = (whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (f, b0) = (whole_of(run, units, m)[j], led_of(run, units, m).0.ls[j].acts);
    lemma_late_unended(h, cfg, run, units, ls, ms, i, m, c, j, kb, p, q);
    lemma_late_past(h, cfg, run, units, ls, ms, i, m, c, j, x, q, n);
    lemma_late_seq(a, b, f, b0, kb, p, q);
}

/// Of view `i`: its timer is due within the period of the acts up to the `Read`, and nothing had ended the connection before it.
#[verifier::spinoff_prover]
proof fn lemma_late_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    p: int, q: int) -> (u: u64)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !run[i].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        armed(run[i], c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& shut_since(g, cfg, ms[j], a, p, q)
        }),
    ensures
        timer_of(run[i], c) == Some(u),
        run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec() matches Some(d) && u <= d && d <= time_of(run[i].hist, whole_of(run, units, i)[j].take(q + 1))
            + ended_for(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j].take(q + 1), true),
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], q),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(homebody(g, a, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < a.len() implies home_act(g, #[trigger] a[v], x) by {
            lemma_home_till(h, ms[j], a, g, x, v);
        }
    }
    lemma_home_clocked(h, cfg, run, units, ls, i, j, ms[j], a, x);
    let (m, kb, n) = lemma_late_found(h, cfg, run, units, i, c, j, a, p, q);
    lemma_late_seen(h, cfg, run, units, ls, ms, i, m, c, j, x, kb, n, p, q);
    lemma_late_cut_state(h, cfg, run, units, ms, i, m, c, j, x);
    lemma_late_left(h, g, cfg, ms[j], a, led_of(run, units, i).0.ls[j].acts, whole_of(run, units, m)[j], led_of(run, units, m).0.ls[j].acts, kb, p, q, x,
        run[m].last_now, run[m + 1].slots[c].q);
    lemma_drain_timer(h, cfg, run, units, ms, i, m, c, j, x, q)
}

/// No `Wake` is owed of a connection closing or draining whose end a `Read` shows after a clock read with nothing heard since.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wake_later(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        one_clock(h),
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !t.r.views[k].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        shut_later(h, cfg, ms[j], pos(t.r, k)),
    ensures
        forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let a = until_tick(ms[j], n)->0;
    let g = h.take(n);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    let (p, q) = choose|p: int, q: int| #[trigger] shut_since(g, cfg, ms[j], a, p, q);
    lemma_ended_facts(t, h, cfg, ls, ms, j, c, k);
    let v = t.r.views[k];
    assert(armed(v, c)) by {
        crate::soon::lemma_view_at(t, h, cfg, ls, ms, j, c, k);
        assert(over_all(t.r, h)) by {
            reveal(told_ok);
        }
        assert(view_sound(v)) by {
            reveal(over_all);
        }
    }
    crate::uses_took::lemma_lives(t, h, cfg, ls, ms, j);
    let u = lemma_late_timer(h, cfg, run, units, ls, ms, i, c, j, x, p, q);
    let d = run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec()->0;
    lemma_wake_none(h, g, cfg, ms[j], a, q, u, d as int);
    assert forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(v, c), Duty::Wake(tt)) by {
        reveal(owing);
        assert(!owes(g, cfg, ms[j], a, timer_of(v, c), Duty::Wake(tt)));
    }
}

} // verus!
