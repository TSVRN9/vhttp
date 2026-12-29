//! The first CONNECTION_CLOSE goes out at the time at which the connection ended (`lemma_tied`), for gone_lift.rs: a clock read finds a
//! closing connection with its close sent, or held back by the limit of RFC 9000 §8.1 (`gone::lemma_clock_holds`), and one that drains or
//! is over sends nothing (§10.2.2).
#![allow(unused_imports)]
use crate::gone_pn::{few, numbers_out};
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

proof fn lemma_turn_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int) -> (r: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= i <= units.len(),
    ensures
        one_turn(run, units, m, r, i),
    decreases i - m,
{
    if m == i {
        i
    } else {
        let r = lemma_turn_end(h, cfg, run, units, ls, m, i - 1);
        if r < i - 1 || units[r] is Observe && units[r]->e is Clock {
            r
        } else {
            lemma_turn_now(h, cfg, run, units, ls, r);
            i
        }
    }
}

/// Only a clock read moves the time.
#[verifier::spinoff_prover]
proof fn lemma_turn_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, r: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= r < units.len(),
        !(units[r] is Observe && units[r]->e is Clock),
    ensures
        run[r + 1].last_now == run[r].last_now,
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_unit_of(h, cfg, run, units, r);
    lemma_quiet_now(run[r], units[r], run[r + 1]);
}

/// One unit of the life of slot `c`: its acts go on, and what it sends is sent at the time of the unit.
pub(crate) proof fn lemma_turn_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, v: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
    ensures
        ({
            let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, k + 1).0.ls[j].acts);
            &&& led_of(run, units, k + 1).0.who[c] == j
            &&& a.is_prefix_of(b)
            &&& a.len() <= v < b.len() && b[v] is Sent ==> time_of(h, b.take(v)) == run[k].last_now
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    assert(stays(run, c, k, k + 1));
    lemma_who_back(h, cfg, run, units, k, k + 1, c);
    lemma_went_on(h, cfg, run, units, k);
    lemma_went_grows(h, run[k], units[k], run[k + 1], w, w2);
    assert(life_grows(w.ls[j], w2.ls[j]));
    if w.ls[j].acts.len() <= v < w2.ls[j].acts.len() && w2.ls[j].acts[v] is Sent {
        lemma_sent_now(h, cfg, run, units, k, c, v);
    }
}

/// What such a turn sends is sent at that time.
proof fn lemma_sent_in_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, r: int, i: int, c: ConnId, j: int, v: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m,
        i <= units.len(),
        one_turn(run, units, m, r, i),
        stays(run, c, m, r),
        led_of(run, units, m).0.who[c] == j,
        0 <= v,
    ensures
        led_of(run, units, r).0.who[c] == j,
        ({
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, r).0.ls[j].acts);
            a.len() <= v < b.len() && b[v] is Sent ==> time_of(h, b.take(v)) == run[m].last_now
        }),
    decreases r - m,
{
    if m < r {
        let k = r - 1;
        assert(stays(run, c, m, k) && one_turn(run, units, m, k, k));
        lemma_sent_in_turn(h, cfg, run, units, ls, m, k, k, c, j, v);
        assert(run[k].slots.contains_key(c) && run[r].slots.contains_key(c) && run[k].last_now == run[m].last_now);
        lemma_turn_step(h, cfg, run, units, ls, k, c, j, v);
        let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, r).0.ls[j].acts);
        if v < a.len() {
            assert(a == b.take(a.len() as int));
            assert(b.take(v) =~= a.take(v));
            assert(b[v] == a[v]);
        }
    }
}

/// Acts that begin with that many packets have them.
proof fn lemma_numbers_grow(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        numbers_out(h, a),
    ensures
        numbers_out(h, b),
{
    crate::act_ok::lemma_pkts_prefix(h, b, a.len() as int);
    assert(b.take(a.len() as int) =~= a);
    let (x, y) = (pkts(h, a), pkts(h, b));
    assert(y =~= x + y.skip(x.len() as int));
    let k = choose|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k);
    crate::gone_pn::lemma_count_add(x, y.skip(x.len() as int), k);
    assert(count_of(pkts(h, b), k) >= spent_count(k));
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
        ({
            let j = led_of(run, units, r).0.who[c];
            few(h, led_of(run, units, i).0.ls[j].acts)
        }),
    ensures
        ({
            let j = led_of(run, units, r).0.who[c];
            let (a, b) = (led_of(run, units, r).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
            unproved(b) || moved_about(h, ls[j]) || closed_by_us(h, a) is Some || sents(b).len() == sents(a).len()
        }),
{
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
            if spent_all(p.out_log) {
                lemma_unfold_v_out_log(p);
                assert(sents(a) == p.out_log.map_values(|d: SpecOutDatagram| d.packets)) by {
                    reveal(logs_as);
                }
                crate::gone_told::lemma_spent_acts(h, a, p.out_log);
                lemma_shut_on(h, cfg, run, units, ls, r, i, c, j);
                lemma_numbers_grow(h, a, b);
                reveal(few);
            }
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
proof fn lemma_shut_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, r: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= r <= units.len(),
        stays(run, c, m, r),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
    ensures
        led_of(run, units, r).0.who[c] == j,
        !(run[r].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, r).0.ls[j].acts),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, r, c);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_shut_alone(run[m], led_of(run, units, m).0, c);
    lemma_quiet_on(h, cfg, run, units, m, r, j);
}

/// The life of slot `c`, not open from view `m` on.
#[verifier::spinoff_prover]
pub proof fn lemma_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        few(h, led_of(run, units, i).0.ls[j].acts),
    ensures
        ({
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
            unproved(b) || moved_about(h, ls[j]) || tied(h, b, a.len() as int, run[m].last_now)
        }),
{
    let r = lemma_turn_end(h, cfg, run, units, ls, m, i);
    assert(stays(run, c, m, r) && stays(run, c, r, i));
    lemma_shut_on(h, cfg, run, units, ls, m, r, c, j);
    lemma_shut_on(h, cfg, run, units, ls, r, i, c, j);
    let (n, d, b) = (led_of(run, units, m).0.ls[j].acts.len() as int, led_of(run, units, r).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    if r < i {
        lemma_turn_shut(h, cfg, run, units, ls, r, i, c);
    }
    if !unproved(b) && !moved_about(h, ls[j]) {
        assert forall|v: int| n <= v < d.len() && (#[trigger] d[v]) is Sent implies time_of(h, d.take(v)) == run[m].last_now by {
            lemma_sent_in_turn(h, cfg, run, units, ls, m, r, i, c, j, v);
        }
        lemma_tied_acts(h, d, b, n, run[m].last_now);
    }
}

/// So it is by the whole acts `g`.
pub proof fn lemma_tied_blind(h: Seq<Ev>, a: Seq<Act>, g: Seq<Act>, n: int, k: int, t: u64)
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

} // verus!
