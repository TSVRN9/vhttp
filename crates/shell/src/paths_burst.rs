//! The burst limit of every life of a run (RFC 9002 §7.7; row mm-rec-paths, docs/areas/cl-recpaths.md): `paths_home::burst_fits`, wherever
//! the client is and however often it moved. Recovery's count of a burst is of the connection and of no path, so the proof is
//! `burst_run`'s: at every view the acts count no more of it than recovery does (`burst_run::lemma_spent_upto`), and each datagram that
//! is no probe was let go within that count.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::burst_run::*;
use crate::exact::*;
use crate::fits_run::*;
use crate::home_ack::{lemma_as_pkt, lemma_flying_at};
use crate::home_end::{lemma_ends_start, lemma_put_all_sent, lemma_transmit_acts, lemma_transmit_ends};
use crate::home_fits::*;
use crate::home_rtt::{lemma_cfg_upto, tps_as};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::paths_home::burst_fits;
use crate::recovered::Rec;
use crate::recs::{all_close, closes_from, flights, tied};
#[cfg(verus_keep_ghost)]
use crate::home_cc::even;
use crate::strip::{blank, is_rec, lemma_blind_tls, same_lives, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_turned_strip, pathed, road, turned};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::flying;
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The clause, of acts
// =====================================================================================================================

/// `burst_fits` of the act `y` after the acts `a`.
pub open spec fn burst_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) ==> burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0
        && can_probe(ps)
}

/// `burst_ok` of every act, after those before it.
#[verifier::opaque]
pub open spec fn all_burst(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> burst_ok(h, cfg, l, a.take(i), #[trigger] a[i])
}

/// Acts with no datagram among them keep it.
proof fn lemma_burst_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: Seq<Act>)
    requires
        all_burst(h, cfg, l, a),
        a.is_prefix_of(g),
        forall|i: int| a.len() <= i < g.len() ==> !((#[trigger] g[i]) is Sent),
    ensures
        all_burst(h, cfg, l, g),
{
    reveal(all_burst);
    assert forall|i: int| 0 <= i < g.len() implies burst_ok(h, cfg, l, g.take(i), #[trigger] g[i]) by {
        if i < a.len() {
            assert(g.take(a.len() as int) =~= a);
            assert(g.take(i) =~= a.take(i));
            assert(g[i] == a[i]);
        }
    }
}

/// ... and recovery's acts are none.
proof fn lemma_burst_recs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        all_burst(h, cfg, l, a),
    ensures
        all_burst(h, cfg, l, join(a, run_acts(r, m, i, j))),
{
    let ys = run_acts(r, m, i, j);
    lemma_steps_rec(r, m, i, j);
    let g = join(a, ys);
    assert(a.is_prefix_of(g)) by {
        assert(g.take(a.len() as int) =~= a);
    }
    assert forall|v: int| a.len() <= v < g.len() implies !((#[trigger] g[v]) is Sent) by {
        assert(g[v] == ys[v - a.len()]);
        assert(is_rec(ys[v - a.len()]));
    }
    lemma_burst_unsent(h, cfg, l, a, g);
}

/// One act more.
proof fn lemma_burst_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        all_burst(h, cfg, l, a),
        burst_ok(h, cfg, l, a, y),
    ensures
        all_burst(h, cfg, l, put(a, y)),
{
    reveal(all_burst);
    if !is_rec(y) {
        let x = moved(a, y);
        let g = a.push(x);
        assert(burst_ok(h, cfg, l, a, x));
        assert forall|i: int| 0 <= i < g.len() implies burst_ok(h, cfg, l, g.take(i), #[trigger] g[i]) by {
            if i < a.len() {
                assert(g.take(i) =~= a.take(i));
                assert(g[i] == a[i]);
            } else {
                assert(g.take(i) =~= a);
            }
        }
    }
}

/// `pathed`'s act keeps it.
proof fn lemma_burst_turned(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
        all_burst(h, cfg, l, a),
    ensures
        all_burst(h, cfg, l, turned(a, i, to)),
{
    reveal(all_burst);
    let g = turned(a, i, to);
    assert forall|k: int| 0 <= k < g.len() implies burst_ok(h, cfg, l, g.take(k), #[trigger] g[k]) by {
        if k < i {
            assert(g.take(k) =~= a.take(k));
            assert(g[k] == a[k]);
        } else if k > i {
            assert(g.take(k) =~= turned(a.take(k - 1), i, to));
            assert(g[k] == a[k - 1]);
            lemma_turned_burst(h, cfg, l, a.take(k - 1), i, to);
        }
    }
}

proof fn lemma_burst_roaded(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
        all_burst(h, cfg, l, a),
    ensures
        all_burst(h, cfg, l, roaded(old, new, c, a, n)),
{
    reveal(pathed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        lemma_burst_turned(h, cfg, l, a, i, road(new, c));
    }
}

// =====================================================================================================================
// One datagram of a transmit
// =====================================================================================================================

/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
proof fn lemma_burst_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        owed_by(h, b, r.at(o)),
        spent_by(h, cfg, l, b, r.at(o)),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n),
    ensures
        burst_ok(h, cfg, l, f, xs[n]),
{
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    if weighs_any(h, at as int, ps) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
        lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
        let e = lemma_flying_at(ps, i);
        let u = lemma_sent_flight(h, r, o, b, xs, m, n);
        let p = stop(r, true, o, xs, n);
        let zs = xs.take(n);
        assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
            assert(zs[i] == xs[i]);
        }
        lemma_put_all_sent(b, zs);
        lemma_owed_weave(h, r, o, b, xs, m, n);
        lemma_spent_weave(h, cfg, l, r, o, b, xs, m, n);
        lemma_far(h, r, true, o, b, xs, m, n);
        assert(owed_by(h, f, r.at(p)) && spent_by(h, cfg, l, f, r.at(p)));
        assert(ld_ok(r) && 0 <= o) by {
            reveal(starts_at);
        }
        if unprobing(r, p, u + 1) {
            lemma_burst_room(r, o, p, u);
        } else {
            lemma_probe_let(h, r, o, b, xs, m, n, u);
        }
    }
}

// =====================================================================================================================
// A transmit of the life's own slot
// =====================================================================================================================

/// The first `n` datagrams, each with recovery's acts at their places.
proof fn lemma_burst_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even(h, r, o, b),
        polls_on(r, o),
        owed_by(h, b, r.at(o)),
        spent_by(h, cfg, l, b, r.at(o)),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        all_burst(h, cfg, l, b),
        0 <= n <= xs.len(),
    ensures
        all_burst(h, cfg, l, weave(r, m, true, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_burst_recs(h, cfg, l, b, r, m, o, stop(r, true, o, xs, 0));
    } else {
        lemma_burst_weave(h, cfg, l, r, o, b, xs, m, n - 1);
        let a = weave(r, m, true, o, b, xs, n - 1);
        lemma_burst_act(h, cfg, l, r, o, b, xs, m, n - 1, a);
        lemma_burst_put(h, cfg, l, a, xs[n - 1]);
        lemma_burst_recs(h, cfg, l, put(a, xs[n - 1]), r, m, stop(r, true, o, xs, n - 1), stop(r, true, o, xs, n));
    }
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_burst_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let l = ls[j];
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
    }
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_tps_back(h, cfg, ls, run, units, i);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_spent_upto(h, cfg, ls, run, units, i, c);
    let n = xs.len() as int;
    lemma_burst_weave(h, cfg, l, r, o, b, xs, m, n);
    lemma_burst_recs(h, cfg, l, weave(r, m, true, o, b, xs, n), r, m, stop(r, true, o, xs, n), r.steps.len() as int);
    lemma_burst_roaded(h, cfg, l, old, new, c, woven(r, m, true, o, b, xs), b.len() as int);
}

/// The datagrams, none with recovery's acts between.
proof fn lemma_burst_puts(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_burst(h, cfg, l, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> burst_ok(h, cfg, l, put_all(b, xs.take(v)), #[trigger] xs[v]),
    ensures
        all_burst(h, cfg, l, put_all(b, xs.take(n))),
    decreases n,
{
    if n > 0 {
        lemma_burst_puts(h, cfg, l, b, xs, n - 1);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_burst_put(h, cfg, l, put_all(b, xs.take(n - 1)), xs[n - 1]);
    }
}

/// Up to its last open datagram, the transmit that ended its connection is woven, and keeps the clause as one of an open connection does.
#[verifier::spinoff_prover]
proof fn lemma_burst_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& forall|q: int| m <= q < a.len() ==> (#[trigger] a[q]) is Sent
        }),
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            all_burst(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let zs = a2.skip(m).take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    assert forall|q: int| 0 <= q < zs.len() implies (#[trigger] zs[q]) is Sent by {
        assert(zs[q] == a2[m + q]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(y.r.at(o) == e.now_state() && y.r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    assert(even(h, y.r, o, b)) by {
        reveal(even);
    }
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_spent_upto(h, cfg, ls, run, units, i, c);
    let n = zs.len() as int;
    lemma_burst_weave(h, cfg, l, y.r, o, b, zs, y.addrs, n);
    lemma_burst_recs(h, cfg, l, weave(y.r, y.addrs, true, o, b, zs, n), y.r, y.addrs, stop(y.r, true, o, zs, n), y.r.steps.len() as int);
}

/// A close after the acts before it: within any burst.
proof fn lemma_burst_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_burst(h, cfg, l, b),
        forall|v: int| 0 <= v < xs.len() ==> ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)),
    ensures
        all_burst(h, cfg, l, put_all(b, xs)),
{
    assert forall|v: int| 0 <= v < xs.len() implies burst_ok(h, cfg, l, put_all(b, xs.take(v)), #[trigger] xs[v]) by {
        lemma_close_weightless(h, xs[v]->Sent_at as int, xs[v]->Sent_ps);
    }
    lemma_burst_puts(h, cfg, l, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// The transmit of a connection that is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_burst_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_burst(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
        if y.n <= m {
            assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
                assert(crate::home_end::quit_act(xs[v]));
            }
            lemma_burst_closes(h, cfg, l, b, xs);
        } else {
            let k = y.n - m;
            let (zs, us) = (xs.take(k), xs.skip(k));
            let g = woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
            assert forall|q: int| m <= q < a2.len() implies (#[trigger] a2[q]) is Sent by {
                assert(a2[q] == xs[q - m]);
            }
            lemma_burst_ended(h, cfg, ls, run, units, i, c, y);
            assert forall|v: int| 0 <= v < us.len() implies ((#[trigger] us[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
                assert(us[v] == xs[k + v]);
                assert(crate::home_end::quit_act(xs[k + v]));
            }
            lemma_burst_closes(h, cfg, l, g, us);
        }
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(!ends_here(old, u, new, w2, j)) by {
            if ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(ending_unit);
            }
        }
        lemma_leads(old, u, new, w, w2, h, c);
        lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && all_close(ps)) by {
            assert(xs[v] == a2[m + v]);
            reveal(closes_from);
        }
        lemma_burst_closes(h, cfg, l, b, xs);
    }
}

// =====================================================================================================================
// Any other unit
// =====================================================================================================================

/// Stripped, a list has the datagrams it had.
proof fn lemma_unsent_strip(a: Seq<Act>)
    ensures
        (forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent)) <==> (forall|i: int| 0 <= i < strip(a).len() ==> !((#[trigger] strip(a)[i]) is Sent)),
    decreases a.len(),
{
    if a.len() > 0 {
        let (d, x) = (a.drop_last(), a.last());
        lemma_unsent_strip(d);
        let (s, t) = (strip(a), strip(d));
        assert(is_rec(x) ==> s == t && !(x is Sent));
        assert(!is_rec(x) ==> s == t.push(blank(x)) && (blank(x) is Sent <==> x is Sent));
        if forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Sent) {
            assert forall|i: int| 0 <= i < d.len() implies !((#[trigger] d[i]) is Sent) by {
                assert(d[i] == a[i]);
            }
            assert(a[a.len() - 1] == x);
            assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]) is Sent) by {
                if i < t.len() {
                    assert(s[i] == t[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]) is Sent) {
            assert forall|i: int| 0 <= i < t.len() implies !((#[trigger] t[i]) is Sent) by {
                assert(s[i] == t[i]);
            }
            if !is_rec(x) {
                assert(s[t.len() as int] == blank(x));
            }
            assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Sent) by {
                if i < d.len() {
                    assert(d[i] == a[i]);
                }
            }
        }
    }
}

/// `g` goes on from `b` as the life `a2` goes on from `a`, with no datagram.
proof fn lemma_unsent_on(a: Seq<Act>, a2: Seq<Act>, b: Seq<Act>, g: Seq<Act>)
    requires
        a.len() <= a2.len() && a2.take(a.len() as int) == a,
        b.is_prefix_of(g),
        strip(b) == strip(a),
        strip(g) == strip(a2),
        forall|i: int| 0 <= i < a2.skip(a.len() as int).len() ==> !((#[trigger] a2.skip(a.len() as int)[i]) is Sent),
    ensures
        forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Sent),
{
    let (xs, ys) = (a2.skip(a.len() as int), g.skip(b.len() as int));
    assert(a2 =~= a + xs);
    assert(g =~= b + ys) by {
        assert(g.take(b.len() as int) =~= b);
    }
    lemma_strip_cat(a, xs);
    lemma_strip_cat(b, ys);
    assert(strip(ys) =~= strip(xs)) by {
        let (p, q, z) = (strip(a), strip(ys), strip(xs));
        assert(p + q == p + z);
        assert((p + q).skip(p.len() as int) =~= q);
        assert((p + z).skip(p.len() as int) =~= z);
    }
    lemma_unsent_strip(xs);
    lemma_unsent_strip(ys);
    assert forall|i: int| b.len() <= i < g.len() implies !((#[trigger] g[i]) is Sent) by {
        assert(g[i] == ys[i - b.len()]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_burst_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        j < led_of(run, units, i).0.ls.len() ==> all_burst(h, cfg, l, whole_of(run, units, i)[j]),
    ensures
        all_burst(h, cfg, l, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (fs, gs) = (whole_of(run, units, i), whole_of(run, units, i + 1));
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let (a, a2) = (if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts);
    let (b, g) = (if j < w.ls.len() { fs[j] } else { Seq::empty() }, gs[j]);
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    lemma_wholes_upto(h, cfg, run, units, i, i + 1);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_led_step(h, cfg, run, units, i);
    assert(a.len() <= a2.len() && a2.take(a.len() as int) =~= a) by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
    }
    assert(strip(g) == strip(a2) && strip(b) == strip(a) && b.is_prefix_of(g)) by {
        reveal(wholes);
        if j < w.ls.len() {
            assert(fs[j].is_prefix_of(gs[j]));
        } else {
            assert(g.take(0) =~= b);
        }
    }
    lemma_unsent_on(a, a2, b, g);
    assert(all_burst(h, cfg, l, b)) by {
        reveal(all_burst);
    }
    lemma_burst_unsent(h, cfg, l, b, g);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_burst_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        all_burst(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (u, w, w2) = (units[i], led_of(run, units, i).0, led_of(run, units, k).0);
        if j < w.ls.len() {
            lemma_tps_back(h, cfg, ls, run, units, i);
            lemma_burst_upto(h, cfg, ls, run, units, i, j);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_burst_open(h, cfg, ls, run, units, i, c);
            } else {
                lemma_unit_at(h, cfg, run, units, i);
                assert(world_ok(run[i], w)) by {
                    reveal(unit_at);
                }
                assert(0 <= j < w.ls.len()) by {
                    assert(run[i].slots.dom().contains(c));
                }
                lemma_burst_shut(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_burst_other(h, cfg, ls[j], run, units, i, j);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// Of the whole lives at the end of a run: each datagram with a packet in flight is within the burst limit or is the probe of a PTO, of
/// a client of however many addresses.
#[verifier::spinoff_prover]
pub proof fn lemma_burst_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        burst_fits(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_burst_upto(h, cfg, ms, run, units, n, j);
    reveal(all_burst);
}

} // verus!
