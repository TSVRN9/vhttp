//! At each datagram of a life whose client stayed, what the pairs seen before it owe (RFC 9002 §7.6.2): they are persisted, or the datagram
//! is the probe of a PTO (item 3 of docs/areas/cl-lotfloor.md). The induction is `paths_kept`'s, over its `each_act`; the pairs judged at
//! each datagram come from `home_judged_life`, and the datagram itself from `paths_kept::lemma_persisted_sent`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_cc::*;
use crate::home_end::*;
use crate::home_fits::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_kept::*;
use crate::theorem::*;
use crate::act_ok::{persists_counted, stays};
use crate::strip::same_lives;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
use crate::woven::*;
use crate::wrote::*;
use crate::recovered::Rec;
use crate::recs::{closes_from, flights, tied};
use crate::numbers::nums;
use crate::fits_run::{lemma_open_any, lemma_open_polled, lemma_owed_upto};
use crate::home_rtt::{lemma_next_pathed, lemma_stayed_back, stayed, tps_as};
use crate::home_unit::acts_as;
use crate::home_tally::{lemma_home_tally, lemma_tally_upto, tally_at, tally_slot};
use crate::judged_run::{ends_here, lemma_far, starts_at, lemma_leads, lemma_pkts_cat, lemma_put_shape, lemma_unit_at, unit_at};
#[cfg(verus_keep_ghost)]
use crate::home_judged::{judged_at, seen_in_run};
#[cfg(verus_keep_ghost)]
use crate::home_judged_life::{lemma_ending_weaves_judged, lemma_open_weaves_judged};
#[cfg(verus_keep_ghost)]
use crate::home_told::{lemma_no_gap_upto, no_gap};
#[cfg(verus_keep_ghost)]
use crate::pathed::{pathed, road};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::homed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// Of the datagram `y`, sent after the acts `a` which skip no number: every pair seen is persisted, or it is the probe of a PTO.
#[verifier::opaque]
pub open spec fn persisted_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) && no_gap(pkts(h, a)) ==> (forall|to: Addr, i: int, j: int|
        #[trigger] seen_in_run(h, cfg, l, a, to, i, j) ==> persisted(h, a, to, i, j)) || probes(h, a) > 0 && can_probe(ps)
}

pub open spec fn persists(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> spec_fn(Seq<Act>, Act) -> bool {
    |f: Seq<Act>, y: Act| persisted_act(h, cfg, l, f, y)
}

pub open spec fn persisted_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    each_act(persists(h, cfg, l), a)
}

proof fn lemma_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        unsent_ok(persists(h, cfg, l)),
{
    assert forall|f: Seq<Act>, y: Act| !(y is Sent) implies #[trigger] persists(h, cfg, l)(f, y) by {
        reveal(persisted_act);
    }
}

/// A datagram that is a close weighs nothing.
proof fn lemma_light(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } ==> crate::recs::all_close(ps),
    ensures
        persisted_act(h, cfg, l, a, y),
{
    reveal(persisted_act);
    if let Act::Sent { at, ps, .. } = y {
        if weighs_any(h, at as int, ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
            assert(ps[i].padding == 0);
            assert(eliciting(ps[i].frames));
            assert(false);
        }
    }
}

/// Datagram `n` of a transmit, woven.
#[verifier::spinoff_prover]
proof fn lemma_weave_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, n: int)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        homed(r, 0),
        crate::rooms::rooms_between(h, r, o, b, xs),
        !given_up(r.at(o), PacketKind::OneRtt),
        ld_ok(r),
        0 <= o <= r.steps.len(),
        0 <= n < xs.len(),
        xs[n] is Sent,
        judged_at(h, cfg, l, weave(r, m, true, o, b, xs, n), r, stop(r, true, o, xs, n), x),
    ensures
        persisted_act(h, cfg, l, weave(r, m, true, o, b, xs, n), xs[n]),
{
    hide(judged_at);
    hide(persisted);
    hide(seen_in_run);
    reveal(persisted_act);
    let f = weave(r, m, true, o, b, xs, n);
    let p = stop(r, true, o, xs, n);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    if weighs_any(h, at as int, ps) && no_gap(pkts(h, f)) {
        lemma_persisted_sent(h, cfg, l, r, o, b, xs, m, n, f, x);
        assert(starts_at(h, r, true, o, b, xs, m)) by {
            reveal(polls_from);
        }
        lemma_far(h, r, true, o, b, xs, m, n);
        assert(0 <= o <= p <= r.steps.len());
        lemma_polls_keys_on(h, cfg, l, r, o, b, xs, m, p);
    }
}

proof fn lemma_polls_keys_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, p: int)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        ld_ok(r),
        0 <= o <= p <= r.steps.len(),
    ensures
        given_up(r.at(p), PacketKind::OneRtt) == given_up(r.at(o), PacketKind::OneRtt),
{
    assert(polls_on(r, o)) by {
        reveal(polls_from);
    }
    lemma_polls_keys(r, o, p, PacketKind::OneRtt);
}

/// A transmit's datagrams, woven, where the pairs are judged in front of each.
#[verifier::spinoff_prover]
proof fn lemma_persisted_sends(
    h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        homed(r, 0),
        crate::rooms::rooms_between(h, r, o, b, xs),
        !given_up(r.at(o), PacketKind::OneRtt),
        ld_ok(r),
        0 <= o <= r.steps.len(),
        persisted_all(h, cfg, l, b),
        forall|n: int| 0 <= n <= xs.len() ==> judged_at(h, cfg, l, #[trigger] weave(r, m, true, o, b, xs, n), r, stop(r, true, o, xs, n), x),
    ensures
        persisted_all(h, cfg, l, woven(r, m, true, o, b, xs)),
        persisted_all(h, cfg, l, pathed(g, woven(r, m, true, o, b, xs), b.len() as int, from, to)),
{
    hide(judged_at);
    let q = persists(h, cfg, l);
    lemma_unsent(h, cfg, l);
    assert(forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent) by {
        reveal(polls_from);
        reveal(datagrams);
    }
    assert forall|v: int| 0 <= v < xs.len() implies q(weave(r, m, true, o, b, xs, v), moved(weave(r, m, true, o, b, xs, v), #[trigger] xs[v])) by {
        assert(xs[v] is Sent);
        lemma_weave_act(h, cfg, l, r, o, b, xs, m, x, v);
    }
    lemma_each_sends(q, r, o, b, xs, m, g, from, to);
}

/// The open connection of slot `c` has its 1-RTT keys.
proof fn lemma_app_keys(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !given_up(run[i].slots[c].q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
{
    hide(server_ok_run);
    lemma_tally_upto(h, cfg, ls, run, units, i);
    reveal(tally_at);
    reveal(tally_slot);
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_persisted_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_open_from(h, cfg, ls, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    let j = w.who[c];
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    crate::rooms::lemma_open_rooms(h, cfg, run, units, i, c);
    lemma_app_keys(h, cfg, ls, run, units, i, c);
    crate::judged_run::lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_grew_at(old.slots[c].q.h3s.conn.ld, r);
    assert(ld_ok(r)) by {
        assert(starts_at(h, r, true, o, b, xs, m)) by {
            reveal(polls_from);
        }
        reveal(starts_at);
    }
    assert forall|n: int| 0 <= n <= xs.len() implies judged_at(h, cfg, ls[j], #[trigger] weave(r, m, true, o, b, xs, n), r, stop(r, true, o, xs, n), x) by {
        lemma_open_weaves_judged(h, cfg, ls, run, units, i, c, x, n);
    }
    lemma_open_weaves_judged(h, cfg, ls, run, units, i, c, x, 0);
    lemma_persisted_sends(h, cfg, ls[j], r, o, b, xs, m, x, new.hist, road(old, c), road(new, c));
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
}

proof fn lemma_grew_at(e: LdRun, r: LdRun)
    requires
        r.grew(e),
    ensures
        r.at(e.steps.len() as int) == e.now_state(),
        e.steps.len() <= r.steps.len(),
{
    reveal(LdRun::grew);
    assert(r.steps.take(e.steps.len() as int) =~= e.steps);
}

/// The transmit that ended its connection.
#[verifier::spinoff_prover]
proof fn lemma_persisted_ending(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u) = (run[i], units[i]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let q = persists(h, cfg, l);
    lemma_unsent(h, cfg, l);
    let y = lemma_ending_weaves_judged(h, cfg, ls, run, units, i, c, x);
    if y.n <= m {
        assert forall|v: int| 0 <= v < xs.len() implies q(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
            assert(crate::home_end::quit_act(xs[v]));
            lemma_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
        }
        lemma_each_puts(q, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
        let g = woven(y.r, y.addrs, true, o, b, zs);
        lemma_ended_from(h, cfg, ls, run, units, i, c, y);
        crate::rooms::lemma_unit_rooms(h, cfg, run, units, i, c, y.r, k);
        lemma_app_keys(h, cfg, ls, run, units, i, c);
        lemma_grew_at(old.slots[c].q.h3s.conn.ld, y.r);
        lemma_persisted_sends(h, cfg, l, y.r, o, b, zs, y.addrs, x, arbitrary(), arbitrary(), arbitrary());
        assert forall|v: int| 0 <= v < us.len() implies q(put_all(g, us.take(v)), moved(put_all(g, us.take(v)), #[trigger] us[v])) by {
            assert(us[v] == xs[k + v]);
            assert(crate::home_end::quit_act(xs[k + v]));
            lemma_light(h, cfg, l, put_all(g, us.take(v)), us[v]);
        }
        lemma_each_puts(q, g, us, us.len() as int);
        assert(us.take(us.len() as int) =~= us);
    }
}

/// What the datagrams of such a unit go from.
#[verifier::spinoff_prover]
proof fn lemma_ended_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            polls_from(h, cfg, ls[j], y.r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs, y.addrs)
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
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == a2[m + v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    lemma_grew_at(e, y.r);
    assert(y.r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(even(h, y.r, o, b)) by {
        reveal(even);
    }
    assert(polls_from(h, cfg, l, y.r, o, b, zs, y.addrs)) by {
        reveal(polls_from);
        reveal(datagrams);
    }
}

/// The transmit of a connection that is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_persisted_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        persisted_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let q = persists(h, cfg, l);
    lemma_unsent(h, cfg, l);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_persisted_ending(h, cfg, ls, run, units, i, c, x);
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
        assert forall|v: int| 0 <= v < xs.len() implies q(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
            assert(xs[v] == a2[m + v]);
            assert(crate::recs::all_close(xs[v]->Sent_ps) && xs[v] is Sent) by {
                reveal(closes_from);
            }
            lemma_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
        }
        lemma_each_puts(q, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// The clause at every view, of the lives whose client stayed as they came to be.
#[verifier::spinoff_prover]
pub proof fn lemma_persisted_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        persisted_all(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < w.ls.len() {
            lemma_unit_at(h, cfg, run, units, i);
            assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
                reveal(unit_at);
            }
            assert(acts_as(w2, acts_next(old, u, new, w))) by {
                reveal(led_next);
            }
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            lemma_persisted_upto(h, cfg, ls, run, units, i, j, x);
        } else {
            reveal(each_act);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_open_from(h, cfg, ls, run, units, i, c);
                lemma_unit_at(h, cfg, run, units, i);
                crate::judged_run::lemma_unit_before(h, old, u, new, w, w2, c);
                lemma_persisted_open(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_persisted_shut(h, cfg, ls, run, units, i, c, x);
            }
        } else {
            lemma_unsent(h, cfg, ls[j]);
            lemma_kept_other(h, cfg, persists(h, cfg, ls[j]), run, units, i, j, b);
        }
    }
}

/// The numbers of the first packets are the first of the numbers.
proof fn lemma_nums_front(s: Seq<Pkt>, n: int, k: PacketKind)
    requires
        0 <= n <= s.len(),
    ensures
        nums(s.take(n), k).is_prefix_of(nums(s, k)),
    decreases s.len() - n,
{
    if n < s.len() {
        lemma_nums_front(s, n + 1, k);
        assert(s.take(n + 1).drop_last() =~= s.take(n));
        let (a, c) = (nums(s.take(n), k), nums(s.take(n + 1), k));
        assert(a.is_prefix_of(c));
    } else {
        assert(s.take(n) =~= s);
    }
}

/// Acts that skip no number begin with acts that skip none.
proof fn lemma_gapless_front(h: Seq<Ev>, a: Seq<Act>, rest: Seq<Act>)
    requires
        no_gap(pkts(h, a + rest)),
    ensures
        no_gap(pkts(h, a)),
{
    let (s, t) = (pkts(h, a + rest), pkts(h, a));
    lemma_pkts_cat(h, a, rest);
    assert(s.take(t.len() as int) =~= t);
    assert forall|k: PacketKind, i: int| 0 <= i < nums(t, k).len() implies #[trigger] nums(t, k)[i] == i by {
        lemma_nums_front(s, t.len() as int, k);
        assert(nums(s, k)[i] == i);
    }
}

/// At each datagram of a whole life whose client stayed, the pairs seen before it are persisted, unless it is a probe.
#[verifier::spinoff_prover]
pub proof fn lemma_persisted_end(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int, x: Addr, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= i < whole_of(run, units, units.len() as int)[j].len(),
    ensures
        ({
            let f = whole_of(run, units, units.len() as int)[j];
            f[i] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps) ==> (forall|to: Addr, p: int, q: int|
                #[trigger] seen_in_run(h, cfg, ls[j], f.take(i), to, p, q) ==> persisted(h, f.take(i), to, p, q)) || probes(h, f.take(i)) > 0
                && can_probe(f[i]->Sent_ps)
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let f = whole_of(run, units, n)[j];
    lemma_persisted_upto(h, cfg, ls, run, units, n, j, x);
    lemma_no_gap_upto(h, cfg, run, units, n, j);
    assert(f.take(i) + f.skip(i) =~= f);
    lemma_gapless_front(h, f.take(i), f.skip(i));
    reveal(each_act);
    reveal(persisted_act);
    assert(persists(h, cfg, ls[j])(f.take(i), f[i]));
}

/// RFC 9002 §7.6.2, of a client that stays: before each datagram that counts in flight, every persistent congestion that the acts
/// showed was counted, or the datagram is the probe of a PTO (`master::losses_counted`).
pub open spec fn counted_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    stays(h, l) ==> forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
        ==> persists_counted(h, cfg, l, l.acts.take(i)) || probes(h, l.acts.take(i)) > 0 && can_probe(ps))
}

/// Of the whole lives: the pairs seen are looked for in one run of packets (`home_tidy::lemma_tidy_upto`), and at each datagram those
/// are persisted (`lemma_persisted_end`).
#[verifier::spinoff_prover]
pub proof fn lemma_counted_sent_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        counted_sent(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    let l = ms[j];
    if stays(h, l) {
        let x = choose|x: Addr| #[trigger] one_address(h, l, x);
        crate::home_end::lemma_stayed_end(h, cfg, run, units, ls, j, x);
        assert(led_of(run, units, n).0.ls == ls) by {
            reveal(lives_are);
        }
        assert(tps_as(led_of(run, units, n).0, ms));
        assert(l.acts == whole_of(run, units, n)[j]);
        crate::home_tidy::lemma_tidy_upto(h, cfg, ms, run, units, n, j, x);
        assert(crate::home_look::looked(h, cfg, l, l.acts)) by {
            reveal(crate::home_look::tidy);
        }
        assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
            ==> persists_counted(h, cfg, l, l.acts.take(i)) || probes(h, l.acts.take(i)) > 0 && can_probe(ps)) by {
            lemma_persisted_end(h, cfg, ms, run, units, j, x, i);
            let f = l.acts.take(i);
            crate::home_look::lemma_looked_take(h, cfg, l, l.acts, i);
            if l.acts[i] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps) && !(probes(h, f) > 0 && can_probe(ps)) {
                assert forall|to: Addr, p: int, q: int| #[trigger] persistent_seen(h, cfg, l, f, to, p, q) implies persisted(h, f, to, p, q) by {
                    crate::home_look::lemma_seen_looked(h, cfg, l, f, to, p, q);
                }
            }
        }
    }
}

} // verus!
