//! `master::gone_kept` of the server's own lives (`lemma_lift_kept`), by gone_kept.rs; here also that the first CONNECTION_CLOSE goes out at the
//! time at which the connection ended (`lemma_tied`): a clock read finds a closing connection with its close sent, or held back by the
//! limit of RFC 9000 §8.1 (`gone::lemma_clock_holds`), and one that drains or is over sends nothing (§10.2.2).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::client_reset::lemma_view_told;
use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled, lemma_sent_now};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::numbered::{spent_all, spent_count};
use quic::datagram::SpecOutDatagram;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The time of a close
// =====================================================================================================================

/// The views from `m` to `r` are of one time, and `r` is the last of them, or `i`.
pub open spec fn one_turn(run: Seq<SpecServer>, units: Seq<Unit>, m: int, r: int, i: int) -> bool {
    &&& m <= r <= i
    &&& forall|k: int| m <= k <= r ==> (#[trigger] run[k]).last_now == run[m].last_now
    &&& r < i ==> units[r] is Observe && units[r]->e is Clock
}

proof fn lemma_turn_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int) -> (r: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m <= i <= units.len(),
    ensures
        one_turn(run, units, m, r, i),
    decreases i - m,
{
    if m == i {
        i
    } else {
        let r = lemma_turn_end(h, cfg, run, units, m, i - 1);
        if r < i - 1 || units[r] is Observe && units[r]->e is Clock {
            r
        } else {
            lemma_unit_of(h, cfg, run, units, r);
            lemma_quiet_now(run[r], units[r], run[r + 1]);
            i
        }
    }
}

/// What such a turn sends is sent at that time.
#[verifier::spinoff_prover]
proof fn lemma_sent_in_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, r: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m,
        i <= units.len(),
        one_turn(run, units, m, r, i),
        stays(run, c, m, r),
        ({
            let j = led_of(run, units, m).0.who[c];
            &&& led_of(run, units, m).0.ls[j].acts.len() <= v < led_of(run, units, r).0.ls[j].acts.len()
            &&& led_of(run, units, r).0.ls[j].acts[v] is Sent
        }),
    ensures
        time_of(h, led_of(run, units, r).0.ls[led_of(run, units, m).0.who[c]].acts.take(v)) == run[m].last_now,
    decreases r - m,
{
    hide(server_ok_run);
    let j = led_of(run, units, m).0.who[c];
    if m < r {
        let k = r - 1;
        let (w, w2) = (led_of(run, units, k).0, led_of(run, units, r).0);
        assert(stays(run, c, m, k));
        lemma_who_back(h, cfg, run, units, m, k, c);
        lemma_who_back(h, cfg, run, units, m, r, c);
        if v >= w.ls[j].acts.len() {
            lemma_sent_now(h, cfg, run, units, k, c, v);
            assert(run[k].last_now == run[m].last_now);
        } else {
            lemma_went_on(h, cfg, run, units, k);
            lemma_went_grows(h, run[k], units[k], run[r], w, w2);
            lemma_led_heard(h, cfg, run, units, k);
            lemma_who_back(h, cfg, run, units, k, k, c);
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts.take(v) =~= w.ls[j].acts.take(v)) by {
                assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
            }
            assert(w2.ls[j].acts[v] == w.ls[j].acts[v]);
            assert(one_turn(run, units, m, k, k));
            lemma_sent_in_turn(h, cfg, run, units, m, k, k, c, v);
        }
    }
}

/// A connection that is not open while the clock is read has sent its close, or is held back, or sends nothing any more.
#[verifier::spinoff_prover]
proof fn lemma_turn_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, r: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= r < i <= units.len(),
        units[r] is Observe && units[r]->e is Clock,
        stays(run, c, r, i),
        !(run[r].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, r).0.who[c];
            let (a, b) = (led_of(run, units, r).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
            unproved(b) || moved_about(h, ls[j]) || closed_by_us(h, a) is Some || sents(b).len() == sents(a).len()
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let j = led_of(run, units, r).0.who[c];
    let (a, b) = (led_of(run, units, r).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    let (p, q) = (run[r].slots[c].q.h3s.conn, run[i].slots[c].q.h3s.conn);
    assert(run[r].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, r, i, c);
    lemma_over(h, cfg, run, units, r, c);
    lemma_unit_of(h, cfg, run, units, r);
    lemma_view_told(h, cfg, run, units, r, c);
    lemma_logs_as(h, run[r], led_of(run, units, r).0.ls[j], run[r].slots[c].q);
    assert(quictls::shut::close_logged(p)) by {
        reveal(state_told);
    }
    if p.v_phase_spec() is Closing {
        if p.v_closes() == 0 {
            lemma_clock_holds(run[r], units[r], run[r + 1], c);
            lemma_held_told(h, cfg, run, units, ls, r, i, c);
            reveal(held_told);
        } else {
            lemma_closed_told(h, a, p);
        }
    } else {
        let n = Some(p.out_log.len());
        assert(state_told(run[r].hist, run[r].last_now, since_to(run, units, r, c, None, n), p)) by {
            reveal(state_told);
        }
        lemma_kept_on(h, cfg, run, units, r, i, c, None, n);
        assert(q.out_log.len() == p.out_log.len()) by {
            reveal(state_told);
        }
        lemma_view_told(h, cfg, run, units, i, c);
        lemma_logs_as(h, run[i], led_of(run, units, i).0.ls[j], run[i].slots[c].q);
        lemma_unfold_v_out_log(p);
        lemma_unfold_v_out_log(q);
        reveal(logs_as);
    }
}

proof fn lemma_closed_later(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        closed_by_us(h, a) is Some,
    ensures
        closed_by_us(h, b) is Some,
    decreases b.len(),
{
    if a.len() < b.len() {
        assert(a =~= b.drop_last().take(a.len() as int)) by {
            assert(a == b.take(a.len() as int));
        }
        lemma_closed_later(h, a, b.drop_last());
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_sents_none(a: Seq<Act>, b: Seq<Act>, v: int)
    requires
        a.is_prefix_of(b),
        a.len() <= v < b.len(),
        b[v] is Sent,
    ensures
        sents(b).len() > sents(a).len(),
    decreases b.len(),
{
    let c = b.drop_last();
    assert(a =~= c.take(a.len() as int)) by {
        assert(a == b.take(a.len() as int));
    }
    if v < c.len() {
        assert(c[v] == b[v]);
        lemma_sents_none(a, c, v);
    } else {
        lemma_sents_grow(a, c);
    }
}

proof fn lemma_sents_grow(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        sents(b).len() >= sents(a).len(),
    decreases b.len(),
{
    if a.len() < b.len() {
        let c = b.drop_last();
        assert(a =~= c.take(a.len() as int)) by {
            assert(a == b.take(a.len() as int));
        }
        lemma_sents_grow(a, c);
    } else {
        assert(a =~= b);
    }
}

/// From the `n`th of the acts `a` on, a first CONNECTION_CLOSE goes out at the time `t`.
#[verifier::opaque]
pub open spec fn tied(h: Seq<Ev>, a: Seq<Act>, n: int, t: u64) -> bool {
    forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Sent && closed_by_us(h, a.take(i)) is None ==> time_of(h, a.take(i)) == t
}

/// The acts `d` of the turn, from the `n`th on, are sent at `t`; and after them there is a close among them, or nothing is sent.
proof fn lemma_tied_acts(h: Seq<Ev>, d: Seq<Act>, b: Seq<Act>, n: int, t: u64)
    requires
        0 <= n,
        d.is_prefix_of(b),
        forall|v: int| n <= v < d.len() && (#[trigger] d[v]) is Sent ==> time_of(h, d.take(v)) == t,
        closed_by_us(h, d) is Some || sents(b).len() == sents(d).len(),
    ensures
        tied(h, b, n, t),
{
    assert(d == b.take(d.len() as int));
    assert forall|v: int| n <= v < b.len() && (#[trigger] b[v]) is Sent && closed_by_us(h, b.take(v)) is None implies time_of(h, b.take(v)) == t by {
        if v < d.len() {
            assert(d[v] == b[v]);
            assert(d.take(v) =~= b.take(v));
        } else {
            assert(d =~= b.take(v).take(d.len() as int));
            if closed_by_us(h, d) is Some {
                lemma_closed_later(h, d, b.take(v));
            }
            lemma_sents_none(d, b, v);
        }
    }
    reveal(tied);
}

/// Slot `c`, not open at view `m`, is one life's and not open at view `r`; its acts go on.
#[verifier::spinoff_prover]
proof fn lemma_shut_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, r: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= r <= units.len(),
        stays(run, c, m, r),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
    ensures
        led_of(run, units, r).0.who[c] == j,
        !(run[r].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, r).0.ls[j].acts),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, r, c);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_shut_alone(run[m], led_of(run, units, m).0, c);
    lemma_quiet_on(h, cfg, run, units, m, r, j);
}

/// The life of slot `c`, not open from view `m` on.
#[verifier::spinoff_prover]
proof fn lemma_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
    ensures
        ({
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
            unproved(b) || moved_about(h, ls[j]) || tied(h, b, a.len() as int, run[m].last_now)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let r = lemma_turn_end(h, cfg, run, units, m, i);
    assert(stays(run, c, m, r) && stays(run, c, r, i));
    lemma_shut_on(h, cfg, run, units, m, r, c, j);
    lemma_shut_on(h, cfg, run, units, r, i, c, j);
    let (n, d, b) = (led_of(run, units, m).0.ls[j].acts.len() as int, led_of(run, units, r).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    if r < i {
        lemma_turn_shut(h, cfg, run, units, ls, r, i, c);
    }
    if !unproved(b) && !moved_about(h, ls[j]) {
        assert forall|v: int| n <= v < d.len() && (#[trigger] d[v]) is Sent implies time_of(h, d.take(v)) == run[m].last_now by {
            lemma_sent_in_turn(h, cfg, run, units, m, r, i, c, v);
        }
        lemma_tied_acts(h, d, b, n, run[m].last_now);
    }
}

/// So it is by the whole acts `g`.
#[verifier::spinoff_prover]
proof fn lemma_tied_blind(h: Seq<Ev>, a: Seq<Act>, g: Seq<Act>, n: int, k: int, t: u64)
    requires
        strip(a) == strip(g),
        starts(a) && starts(g),
        0 <= n <= a.len(),
        0 <= k <= g.len(),
        strip(a.take(n)) == strip(g.take(k)),
        tied(h, a, n, t),
    ensures
        tied(h, g, k, t),
{
    assert forall|i: int| k <= i < g.len() && (#[trigger] g[i]) is Sent && closed_by_us(h, g.take(i)) is None implies time_of(h, g.take(i)) == t by {
        let v = lemma_place(a, g, i);
        if v < n {
            lemma_strip_take(a, v, n);
            lemma_strip_take(g, k, i);
        }
        assert(a[v] is Sent);
        assert(starts(a.take(v)) && starts(g.take(i)));
        lemma_blind(h, a.take(v));
        lemma_blind(h, g.take(i));
        lemma_blind_closed(h, a.take(v));
        lemma_blind_closed(h, g.take(i));
        reveal(tied);
    }
    reveal(tied);
}

// =====================================================================================================================
// The drop
// =====================================================================================================================

/// Why the connection of slot `c`, that unit `m` ended for nothing it heard, is Closed at view `i`: `kept_till` over the acts of its life.
#[verifier::spinoff_prover]
proof fn lemma_kept_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, a: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        spoke_last(a, v),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| token_came(h, a, run[i].hist.len() as int)
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_path(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let q = run[i].slots[c].q.h3s.conn;
    let x = since_to(run, units, i, c, Some(end_of(run, m, c)), None);
    lemma_kept_view(h, cfg, run, units, m, i, c, v);
    assert(kept_till(run[i].hist, run[i].last_now, x, q, end_of(run, m, c))) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    assert(run[i].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_view_told(h, cfg, run, units, i, c);
    lemma_logs_as(h, run[i], led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]], run[i].slots[c].q);
    if token_end(run[i].hist, q) {
        lemma_token_told(h, a, run[i].hist.len() as int, q);
    } else if spent_all(q.out_log) {
        assert(sents(a) == q.out_log.map_values(|l: SpecOutDatagram| l.packets)) by {
            reveal(logs_as);
            lemma_unfold_v_out_log(q);
        }
        lemma_spent_acts(h, a, q.out_log);
    } else if x.timed {
        let k = choose|k: int| 0 <= k < i && stays(run, c, k, i) && #[trigger] times_out(run[k], units[k], run[k + 1], c);
        if !timed_slot(run, units, k, i, c) {
            lemma_asked_told(h, cfg, run, units, ls, k, i, c);
        }
    }
}

/// Those of them that are of the acts are of the whole acts too.
proof fn lemma_why_blind(h: Seq<Ev>, a: Seq<Act>, g: Seq<Act>, at: int)
    requires
        strip(a) == strip(g),
        starts(a) && starts(g),
    ensures
        token_came(h, a, at) ==> token_came(h, g, at),
        asked_path(h, a) ==> asked_path(h, g),
        pkts(h, a) == pkts(h, g),
        time_of(h, a) == time_of(h, g),
{
    lemma_blind(h, a);
    lemma_blind(h, g);
}

/// The whole acts of the life at view `m`, where its connection was not open: the first of `g`, all but the last of its acts, and the rest are
/// no open connection's.
#[verifier::spinoff_prover]
proof fn lemma_shut_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>, f: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        f == whole_of(run, units, m)[j],
    ensures
        f.len() < g.len(),
        g.drop_last().take(f.len() as int) == f,
        !works_on(g.drop_last(), f.len() as int),
        led_of(run, units, m).0.ls[j].acts.len() <= b.len() - 1,
        strip(b.drop_last().take(led_of(run, units, m).0.ls[j].acts.len() as int)) == strip(f),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (a0, a) = (led_of(run, units, m).0.ls[j].acts, b.drop_last());
    assert(run[m].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, m, m, c);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_shut_alone(run[m], led_of(run, units, m).0, c);
    lemma_quiet_since(h, cfg, run, units, m, i, j);
    assert(a0.is_prefix_of(a) && !works_on(a, a0.len() as int)) by {
        reveal(quiet_since);
    }
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, m, n);
    assert(strip(f) == strip(a0) && f.is_prefix_of(g)) by {
        reveal(wholes);
    }
    lemma_before_gone(a0, b, f, g);
    assert(a.take(a0.len() as int) == a0);
    if works_on(g.drop_last(), f.len() as int) {
        lemma_blind_works(a, g.drop_last(), a0.len() as int, f.len() as int);
    }
}

/// The parts of `lasted_at`.
#[verifier::spinoff_prover]
proof fn lemma_lasted(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, f: Seq<Act>, now: u64)
    requires
        f.len() <= g.len(),
        g.take(f.len() as int) == f,
        !works_on(g, f.len() as int),
        now >= time_of(h, f) + kept_for(h, cfg, l, f, false),
        time_of(h, g) == now,
        unproved(g) || tied(h, g, f.len() as int, time_of(h, f)),
    ensures
        lasted_at(h, cfg, l, g, f.len() as int),
{
    hide(kept_for);
    hide(unproved);
    hide(closed_by_us);
    hide(time_of);
    hide(works_on);
    hide(only_closes);
    reveal(tied);
}

/// The tie of the whole acts `e`.
#[verifier::spinoff_prover]
proof fn lemma_whole_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, a: Seq<Act>, e: Seq<Act>, k: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(e),
        starts(a) && starts(e),
        0 <= k <= e.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= a.len(),
        strip(a.take(led_of(run, units, m).0.ls[j].acts.len() as int)) == strip(e.take(k)),
        !moved_about(h, ts[j]),
    ensures
        unproved(e) || tied(h, e, k, run[m].last_now),
{
    lemma_tied(h, cfg, run, units, ts, m, i, c, j);
    if unproved(a) {
        lemma_unproved_blind(a, e);
    } else {
        lemma_tied_blind(h, a, e, led_of(run, units, m).0.ls[j].acts.len() as int, k, run[m].last_now);
    }
}

/// It was kept for three times its PTO.
#[verifier::spinoff_prover]
proof fn lemma_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, x: Addr, j: int,
    b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        spoke_last(b.drop_last(), v),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        !moved_about(h, ts[j]),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], g.drop_last(), n),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (a, e) = (b.drop_last(), g.drop_last());
    let f = whole_of(run, units, m + 1)[j];
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_stayed_at(h, cfg, run, units, ls, m, units.len() as int, j, x);
    lemma_led_heard(h, cfg, run, units, m + 1);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, units.len() as int, j, x);
    assert(homebody(h, led_of(run, units, m + 1).0.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_end_late(h, cfg, run, units, ls, m, i, c, v, x, j, f);
    lemma_shut_acts(h, cfg, run, units, m + 1, i, c, j, b, g, f);
    lemma_why_blind(h, a, e, 0);
    assert(time_of(h, a) == run[i].last_now) by {
        assert(run[i].slots.contains_key(c));
        lemma_who_back(h, cfg, run, units, i, i, c);
        lemma_idled(h, cfg, run, units, i);
        reveal(idled_at);
    }
    lemma_ender_now(h, cfg, run, units, m, i, c, v);
    lemma_whole_tied(h, cfg, run, units, ts, m + 1, i, c, j, a, e, f.len() as int);
    lemma_lasted(h, cfg, ls[j], e, f, run[i].last_now);
}

/// The unit that ended it is no clock read.
#[verifier::spinoff_prover]
proof fn lemma_ender_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        spoke_last(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v),
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
}

/// Of the whole life of a connection to `x`: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
    ensures
        gone_kept(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    let g = z.acts.drop_last();
    if z.acts.len() > 0 && z.acts.last() is Gone && exists|s: int| #[trigger] spoke_last(g, s) {
        let s = choose|s: int| #[trigger] spoke_last(g, s);
        assert(server_ok_run(h, cfg, run, units)) by {
            reveal(run_told);
        }
        lemma_rest_last(l, z);
        let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
        let a = l.acts.drop_last();
        assert(a =~= led_of(run, units, i).0.ls[j].acts);
        let at = run[i].hist.len() as int;
        let v = lemma_spoke_blind(a, g, s);
        let m = lemma_ends_unit(h, cfg, run, units, i, c);
        if !run[m].slots.contains_key(c) {
            lemma_born_mute(h, cfg, run, units, m, i, c, v);
        }
        assert(strip(z.acts) == strip(l.acts)) by {
            reveal(same_life);
        }
        if moved_about(h, l) {
            lemma_moved(h, l, z);
            assert(false);
        }
        lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, a);
        lemma_why_blind(h, a, g, at);
        if end_of(run, m, c) <= run[i].last_now {
            lemma_lasts(h, cfg, run, units, ts, ls, m, i, c, v, x, j, l.acts, z.acts);
        } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
            let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
            assert(tps_as(led_of(run, units, n).0, ts));
            lemma_timed_waited(h, cfg, run, units, ts, ls, k, i, c, x, l.acts, z.acts);
        }
    }
}

} // verus!
