//! For `uses_took`: nothing had ended the connection before the packet that did, but for `ended_arms::arms_left`. The unit that took that
//! packet began at an open connection, where nothing had to (`refused_when::lemma_view_up`), and the packet is the first act the unit added
//! (`gone_first::lemma_run_first`), so the acts before it say what those of that view say (rows owes-lift, asleep-tls-end).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::alike;
use crate::blind_timely::{lemma_must_shut, lemma_them_same};
use crate::cut_run::cut;
use crate::ended_arms::{arms_left, lemma_must_on, lemma_them_on, unended_left};
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{lemma_took_blind, took_far};
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::refused_when::lemma_view_up;
use crate::resting::lemma_run_len;
use crate::still::{all_within, lemma_folds_then, lemma_must_then, within};
use crate::shut_silent::lemma_acts_in;
use crate::uses_ended::lemma_acts_heard_at;
use crate::strip::*;
use crate::theorem::*;
use crate::timely::{no_end, tp_known};
use crate::took_run::{cut_at, lemma_cut_at, lemma_packet_first};
use crate::uses_close::{lemma_grew, lemma_grew_life, lemma_named_in, lemma_no_end_at, lemma_ok_run};
use crate::uses_ended::unended_upto;
use crate::woven::*;
use quic::route::ConnId;

verus! {

/// Nothing by the acts `y` had ended the connection.
#[verifier::opaque]
pub(crate) open spec fn open_before(g: Seq<Ev>, cfg: SpecConfig, z: Life, y: Seq<Act>) -> bool {
    &&& all_within(y, g.len() as int)
    &&& !must_close(g, cfg, z, y)
    &&& !closed_by_them(g, y)
}

/// It holds of the view the ending unit `m` began at, by the history `g` of the later view `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= m < i < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len() && j < ls.len(),
    ensures
        open_before(run[i].hist, cfg, ls[j], led_of(run, units, m).0.ls[j].acts),
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let l = w.ls[j];
    let (g0, g) = (run[m].hist, run[i].hist);
    assert(run[m].slots[c].q.v_conn_spec() == run[m].slots[c].q.h3s.conn);
    lemma_run_len(h, cfg, run, units);
    lemma_ok_run(h, cfg, run, units);
    lemma_prefixes(h, cfg, run, units, i, m);
    lemma_grew(h, cfg, run, units, ls, m, j);
    lemma_acts_in(h, cfg, run, units, m, c);
    lemma_acts_heard_at(h, cfg, run, units, m, c);
    assert(!closed_by_them(g, l.acts) && all_within(l.acts, g.len() as int)) by {
        lemma_unclosed_at(h, cfg, run, units, i, m, c);
    }
    lemma_no_end_at(h, cfg, run, units, m, c);
    lemma_named_in(h, g0, cfg, ls, j, l);
    if must_close(g, cfg, ls[j], l.acts) {
        lemma_must_then(g, g0, cfg, ls[j], l.acts);
        reveal(no_end);
        assert(false);
    }
    reveal(open_before);
}

/// The history of view `m` is the start of that of view `i`, and that of the whole run.
#[verifier::spinoff_prover]
proof fn lemma_prefixes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= i <= units.len(),
    ensures
        run[m].hist == run[i].hist.take(run[m].hist.len() as int),
        run[m].hist.len() <= run[i].hist.len() <= h.len(),
        run[i].hist == h.take(run[i].hist.len() as int),
{
    hide(server_ok_run);
    lemma_ok_run(h, cfg, run, units);
    lemma_run_len(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::amps_named::lemma_hist_grows(h, cfg, run, units, m, i);
    assert(run[m].hist == run[i].hist.take(run[m].hist.len() as int)) by {
        assert(run[m].hist =~= run[i].hist.take(run[m].hist.len() as int));
    }
}

/// The client had closed nothing by the acts of a view of an open connection.
#[verifier::spinoff_prover]
proof fn lemma_unclosed_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run.len() == units.len() + 1,
        0 <= m < i < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].hist == h.take(run[i].hist.len() as int),
        run[i].hist.len() <= h.len(),
        run[m].hist.len() <= run[i].hist.len(),
        all_within(led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts, run[m].hist.len() as int),
    ensures
        ({
            let a = led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts;
            !closed_by_them(run[i].hist, a) && all_within(a, run[i].hist.len() as int)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let l = w.ls[w.who[c]];
    let (a, g) = (l.acts, run[i].hist);
    assert(run[m].slots[c].q.v_conn_spec() == run[m].slots[c].q.h3s.conn);
    lemma_ok_run(h, cfg, run, units);
    crate::timely::lemma_opens_fine(h, cfg, run, units, m);
    crate::shut::lemma_shut_upto(h, cfg, run, units, m);
    crate::drained::lemma_drained_upto(h, cfg, run, units, m);
    lemma_view_up(h, cfg, run[m], w, c);
    assert forall|k: int| 0 <= k < a.len() implies within(#[trigger] a[k], g.len() as int) by {
        assert(within(a[k], run[m].hist.len() as int));
    }
    lemma_folds_then(h, g, cfg, l, a);
    reveal(crate::still::says_same);
}

/// **Nothing had ended the connection by the packet `s`** that ended it, if none of `arms_left` had.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_unended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& 0 < s < a.len() && strip(b.take(v)) == strip(a.take(s))
            &&& 0 < v < b.len()
            &&& unended_left(g, cfg, ms[j], a, s)
        }),
    ensures
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s),
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (z, y) = (ms[j], led_of(run, units, m).0.ls[j].acts);
    lemma_open_before(h, cfg, run, units, ls, i, m, c, j);
    lemma_took_first(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_took_places(h, cfg, run, units, ls, i, m, j, v);
    let p = a.take(s);
    let q = y.take(v);
    assert(alike(z, ls[j], p, q)) by {
        lemma_took_alike(z, ls[j], a, b, y, s, v);
    }
    assert(reads_heard(h, ls[j])) by {
        reveal(same_life);
        crate::blind::lemma_blind_heard(h, cfg, z, ls[j]);
    }
    lemma_rest(h, g, cfg, z, ls[j], a, y, s, v);
}

/// The act that ends the connection, the packet or a `Read` of it, was not among the acts of the view the ending unit began at: those had nothing that had to end it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_not_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int)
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
        v < led_of(run, units, m).0.ls[j].acts.len(),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 < s < a.len() && strip(b.take(v)) == strip(a.take(s))
            &&& blank(b[v]) == blank(a[s]) && (a[s] is Opened || a[s] is Read) && (b[v] is Opened || b[v] is Read)
            &&& 0 < v < b.len()
            &&& closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1))
        }),
    ensures
        false,
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (z, y) = (ms[j], led_of(run, units, m).0.ls[j].acts);
    assert(i > m);
    lemma_open_before(h, cfg, run, units, ls, i, m, c, j);
    lemma_took_places(h, cfg, run, units, ls, i, m, j, v);
    lemma_took_places(h, cfg, run, units, ls, i, m, j, v + 1);
    let p = a.take(s + 1);
    let q = y.take(v + 1);
    assert(strip(b.take(v + 1)) == strip(p)) by {
        assert(b.take(v + 1).drop_last() =~= b.take(v) && p.drop_last() =~= a.take(s));
        assert(b.take(v + 1).last() == b[v] && p.last() == a[s]);
        assert(!is_rec(a[s]) && !is_rec(b[v])) by {
            assert(a[s] is Opened || a[s] is Read);
        }
    }
    assert(alike(z, ls[j], p, q)) by {
        lemma_took_alike(z, ls[j], a, b, y, s + 1, v + 1);
    }
    assert(reads_heard(h, ls[j])) by {
        reveal(same_life);
        crate::blind::lemma_blind_heard(h, cfg, z, ls[j]);
    }
    if closed_by_them(g, p) {
        lemma_them_not(g, cfg, z, ls[j], p, y, v + 1);
    } else {
        lemma_front_within(a, g.len() as int, s + 1);
        lemma_must_not(h, g, cfg, z, ls[j], p, y, v + 1);
    }
}

/// The view's acts stand first in the later ones, and in the final life's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_took_places(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, m: int, j: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= m < i < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= v <= led_of(run, units, m).0.ls[j].acts.len(),
    ensures
        ({
            let (b, y) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
            &&& b.take(v) == y.take(v)
            &&& j < ls.len() && y.is_prefix_of(ls[j].acts)
        }),
{
    hide(server_ok_run);
    let (b, y) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
    crate::named::lemma_later(h, cfg, run, units, m, i);
    assert(y.is_prefix_of(b)) by {
        reveal(crate::named::later);
        reveal(crate::master::grows);
    }
    assert(b.take(v) =~= y.take(v));
    lemma_grew_life(h, cfg, run, units, ls, m, j);
}

pub(crate) proof fn lemma_took_alike(z: Life, t: Life, a: Seq<Act>, b: Seq<Act>, y: Seq<Act>, s: int, v: int)
    requires
        same_life(t, z),
        starts(a) && starts(b),
        0 < s <= a.len(),
        0 < v <= y.len(),
        v <= b.len(),
        b.take(v) == y.take(v),
        strip(b.take(v)) == strip(a.take(s)),
    ensures
        alike(z, t, a.take(s), y.take(v)),
{
    reveal(same_life);
    let (p, q) = (a.take(s), y.take(v));
    assert(t =~= (Life { acts: t.acts, ..z }));
    assert(p[0] == a[0]);
    assert(q[0] == b[0]) by {
        assert(b.take(v)[0] == b[0]);
    }
}

/// The arms, each said of the acts until `s`, which say what the first `v` of the view's `y` do.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rest(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, t: Life, a: Seq<Act>, y: Seq<Act>, s: int, v: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        reads_heard(h, z),
        reads_heard(h, t),
        y.is_prefix_of(t.acts),
        closed_by_us(g, a.take(s)) is None,
        0 <= s < a.len(),
        0 <= v <= y.len(),
        alike(z, t, a.take(s), y.take(v)),
        open_before(g, cfg, t, y),
        unended_left(g, cfg, z, a, s),
    ensures
        unended_upto(g, cfg, z, a, s),
{
    hide(must_close);
    assert forall|i: int| 0 <= i <= s implies !ending(g, cfg, z, #[trigger] a.take(i)) by {
        let e = a.take(i);
        assert(!arms_left(g, cfg, z, e));
        assert(a.take(s).take(i) =~= e);
        assert(a.take(s).is_prefix_of(z.acts));
        lemma_front_within(a, g.len() as int, s);
        if closed_by_us(g, e) is Some {
            crate::gone_wake::lemma_closed_stays(g, a, i, s);
        }
        if closed_by_them(g, e) {
            lemma_them_on(g, a.take(s), i);
            lemma_them_not(g, cfg, z, t, a.take(s), y, v);
        }
        if must_close(g, cfg, z, e) {
            lemma_must_on(h, g, cfg, z, a.take(s), i);
            lemma_must_not(h, g, cfg, z, t, a.take(s), y, v);
        }
    }
}

proof fn lemma_front_within(a: Seq<Act>, n: int, s: int)
    requires
        all_within(a, n),
        0 <= s <= a.len(),
    ensures
        all_within(a.take(s), n),
{
    assert forall|k: int| 0 <= k < a.take(s).len() implies within(#[trigger] a.take(s)[k], n) by {
        assert(a.take(s)[k] == a[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_them_not(g: Seq<Ev>, cfg: SpecConfig, z: Life, t: Life, p: Seq<Act>, y: Seq<Act>, v: int)
    requires
        0 <= v <= y.len(),
        alike(z, t, p, y.take(v)),
        open_before(g, cfg, t, y),
        closed_by_them(g, p),
    ensures
        false,
{
    lemma_them_same(g, cfg, z, t, p, y.take(v));
    lemma_them_on(g, y, v);
    reveal(open_before);
}

#[verifier::spinoff_prover]
proof fn lemma_must_not(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, t: Life, p: Seq<Act>, y: Seq<Act>, v: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        reads_heard(h, t),
        y.is_prefix_of(t.acts),
        0 <= v <= y.len(),
        alike(z, t, p, y.take(v)),
        open_before(g, cfg, t, y),
        must_close(g, cfg, z, p),
    ensures
        false,
{
    hide(must_close);
    lemma_must_shut(g, cfg, z, t, p, y.take(v));
    assert(all_within(y, g.len() as int)) by {
        reveal(open_before);
    }
    lemma_must_on(h, g, cfg, t, y, v);
    reveal(open_before);
}

/// The packet is the first act that the ending unit added.
#[verifier::spinoff_prover]
proof fn lemma_took_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
    ensures
        v <= led_of(run, units, m).0.ls[j].acts.len(),
{
    hide(server_ok_run);
    if led_of(run, units, m).0.ls[j].acts.len() < v {
        lemma_cut_at(h, cfg, run, units, ms, i, m, c, j, x);
        let (r2, u2) = cut(run, units, i);
        lemma_run_len(h, cfg, run, units);
        lemma_packet_first(run[i].hist, cfg, run, units, r2, u2, ms, i, m, c, v, j, x);
    }
}

} // verus!
