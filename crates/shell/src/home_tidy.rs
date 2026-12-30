//! What one look lost stays looked and swept over a run (`master::lost_together`, `home_look::tidy`; RFC 9002 §6.1, §7.6), of the whole lives:
//! births, datagrams, pumps, clock reads, the timer, a transmit and every other unit keep it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::all_judged;
use crate::exact::*;
use crate::lives::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use crate::home_ack::apart_all;
use crate::home_log::*;
#[cfg(verus_keep_ghost)]
use crate::home_tally::lemma_tally_upto;
#[cfg(verus_keep_ghost)]
use crate::probe_at::lemma_owes_upto;
#[cfg(verus_keep_ghost)]
use crate::home_run::sent_or_said;
use crate::home_look::*;
use crate::home::homebody;
use quic::route::ConnId;
use crate::home_rtt::*;
use crate::home_unit::*;
use crate::judged_run::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use crate::judged_run::lemma_nth_mono;
#[cfg(verus_keep_ghost)]
use crate::home_end::lemma_transmit_acts;
#[cfg(verus_keep_ghost)]
use crate::woven::wholes;
#[cfg(verus_keep_ghost)]
use crate::home_run::home_slot;
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_put_shape};
#[cfg(verus_keep_ghost)]
use crate::woven::{end_ld, cut_ld, cut_history, cut_before, cut_there};
use crate::wrote::leader;
use quic::h3s_event::AppEvent;

verus! {

/// What the run says of the whole acts of a life that stayed.
#[verifier::spinoff_prover]
proof fn lemma_whole_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        ({
            let g = whole_of(run, units, k)[j];
            &&& all_judged(h, g)
            &&& homebody(h, g, x)
            &&& g.len() > 0 && (g[0] is Opened || g[0] is Refused)
            &&& apart_all(pkts(h, g))
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    crate::home_fired::lemma_whole_home(h, cfg, run, units, k, j, x);
    lemma_cfg_upto(h, cfg, run, units, k);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, k);
    assert(world_ok(run[k], w)) by {
        crate::home_pto::lemma_view_in(h, cfg, run, units, k);
    }
    let (g, m) = (fs[j], w.ls[j]);
    assert(strip(g) == strip(m.acts) && starts(g) && fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    assert(all_judged(h, g)) by {
        reveal(crate::judged_run::judged_at);
    }
    assert(ticks_ok(run[k].hist, m));
    assert(starts(m.acts));
    lemma_strip_len(g);
    lemma_strip_len(m.acts);
    assert(blank(g[0]) == blank(m.acts[0]));
    lemma_blind(h, g);
    lemma_blind(h, m.acts);
    assert(crate::numbers::lives_rise(w.ls));
    crate::numbers::lemma_numbers_rise(h, m);
}

/// At every view a life that stayed is looked and swept.
#[verifier::spinoff_prover]
pub proof fn lemma_tidy_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        tidy(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        assert(false);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
            reveal(unit_at);
        }
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        lemma_whole_shape(h, cfg, run, units, k, j, x);
        let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
                assert(life_grows(w.ls[m], w2.ls[m]));
            }
            lemma_tidy_upto(h, cfg, ls, run, units, i, j, x);
            lemma_whole_shape(h, cfg, run, units, i, j, x);
        } else {
            assert(pkts(h, b).len() == 0);
            lemma_tidy_bare(h, cfg, ls[j], b);
            reveal(all_judged);
        }
        assert(tidy(h, cfg, ls[j], b) && all_judged(h, b));
        if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                lemma_tidy_old(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_tidy_born(h, cfg, ls, run, units, i, c, x);
                assert(b == Seq::<Act>::empty());
                reveal(tidy_on);
            }
        } else if ends_here(old, u, new, w2, j) {
            let c = leader(w2, j);
            lemma_tidy_ends(h, cfg, ls, run, units, i, j, x);
        } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
            crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
            lemma_tidy_cut(h, cfg, ls, run, units, i, j, x);
        } else {
            let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
            let xs = w2.ls[j].acts.skip(n);
            lemma_put_shape(old, u, new, w, w2, fs, j);
            assert(whole_of(run, units, k)[j] == put_all(b, xs));
            lemma_tidy_put(h, cfg, ls[j], b, xs, x);
        }
    }
}

/// The first acts of a unit count the same marks as the unit's.
proof fn lemma_marks_front(tx: bool, zs: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        zs.is_prefix_of(xs),
        0 <= n <= zs.len(),
    ensures
        marks_in(zs, tx, n) == marks_in(xs, tx, n),
    decreases n,
{
    if n > 0 {
        lemma_marks_front(tx, zs, xs, n - 1);
        assert(zs[n - 1] == xs[n - 1]);
    }
}

proof fn lemma_marks_later(tx: bool, xs: Seq<Act>, i: int, n: int)
    requires
        0 <= i <= n <= xs.len(),
    ensures
        marks_in(xs, tx, i) <= marks_in(xs, tx, n),
    decreases n - i,
{
    if i < n {
        lemma_marks_later(tx, xs, i, n - 1);
    }
}

/// ... and are woven the same.
proof fn lemma_weave_front(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, zs: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        zs.is_prefix_of(xs),
        0 <= n <= zs.len(),
    ensures
        weave(r, m, tx, o, b, zs, n) == weave(r, m, tx, o, b, xs, n),
    decreases n,
{
    lemma_marks_front(tx, zs, xs, n);
    if n > 0 {
        lemma_weave_front(r, m, tx, o, b, zs, xs, n - 1);
        lemma_marks_front(tx, zs, xs, n - 1);
        assert(zs[n - 1] == xs[n - 1]);
    }
}

/// Where the first acts `zs` took every step, the rest are put behind them.
proof fn lemma_weave_behind(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, zs: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        zs.is_prefix_of(xs),
        zs.len() <= n <= xs.len(),
        0 <= o <= r.steps.len(),
        stop(r, tx, o, zs, zs.len() as int) == r.steps.len(),
    ensures
        weave(r, m, tx, o, b, xs, n) == put_all(weave(r, m, tx, o, b, zs, zs.len() as int), xs.subrange(zs.len() as int, n)),
    decreases n,
{
    let k = zs.len() as int;
    if n == k {
        lemma_weave_front(r, m, tx, o, b, zs, xs, k);
        assert(xs.subrange(k, n) =~= Seq::<Act>::empty());
    } else {
        lemma_weave_behind(r, m, tx, o, b, zs, xs, n - 1);
        let len = r.steps.len() as int;
        lemma_marks_front(tx, zs, xs, k);
        lemma_marks_later(tx, xs, k, n - 1);
        lemma_marks_later(tx, xs, n - 1, n);
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, k), marks_in(xs, tx, n - 1));
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
        assert(stop(r, tx, o, xs, n - 1) == len && stop(r, tx, o, xs, n) == len);
        assert(run_acts(r, m, len, len) =~= Seq::<Act>::empty());
        let a = put(weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        assert(a + Seq::<Act>::empty() =~= a);
        assert(xs.subrange(k, n).drop_last() =~= xs.subrange(k, n - 1));
    }
}

/// RFC 9000 §10.2: a datagram that ends the connection keeps the life tidy: its acts are recovery's up to the packet that ended
/// it, and the rest put behind them.
#[verifier::spinoff_prover]
proof fn lemma_tidy_cut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        tidy(h, cfg, ls[j], whole_of(run, units, i)[j]),
        all_judged(h, whole_of(run, units, i)[j]),
    ensures
        tidy(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let now = u->Datagram_now;
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::home_fired::lemma_cut_route(h, old, u, new, w, w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (e, z, addrs) = (p.h3s.conn.ld, cut_ld(old, now, new, c), new.slots[c].addrs);
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let o = e.steps.len() as int;
    let (d, from, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_rnd);
    let zs = if shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) {
        crate::home_end::lemma_cut_own(h, cfg, ls, run, units, i, j, x)
    } else {
        // no step was taken
        assert(z.steps =~= e.steps) by {
            assert(cut_there(old, now, new, c));
            let y = choose|y: LdRun| #[trigger] cut_history(old, now, new, c, y);
            assert(cut_history(old, now, new, c, z));
            let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
            crate::ending_heard::lemma_cut_grew(e, e, q.log, p.log.len(), quic::api_spec::ld_run::clamped(now, p.h3s.conn.now), k, z);
            reveal(LdRun::grew);
        }
        assert(run_acts(z, addrs, o, o) =~= Seq::<Act>::empty());
        assert(b + Seq::<Act>::empty() =~= b);
        assert(Seq::<Act>::empty().is_prefix_of(xs));
        Seq::<Act>::empty()
    };
    let k = zs.len() as int;
    let len = z.steps.len() as int;
    let a = woven(z, addrs, false, o, b, zs);
    assert(tidy(h, cfg, ls[j], a) && all_judged(h, a));
    assert(run_acts(z, addrs, len, len) =~= Seq::<Act>::empty());
    assert(weave(z, addrs, false, o, b, zs, k) + Seq::<Act>::empty() =~= weave(z, addrs, false, o, b, zs, k));
    assert(a == weave(z, addrs, false, o, b, zs, k));
    let n = xs.len() as int;
    lemma_weave_behind(z, addrs, false, o, b, zs, xs, n);
    let rest = xs.subrange(k, n);
    assert(woven(z, addrs, false, o, b, xs) == put_all(a, rest)) by {
        lemma_marks_front(false, zs, xs, k);
        lemma_marks_later(false, xs, k, n);
        lemma_nth_mono(z.steps, false, o, marks_in(xs, false, k), marks_in(xs, false, n));
        assert(stop(z, false, o, xs, n) == len);
        let g = weave(z, addrs, false, o, b, xs, n);
        assert(g + Seq::<Act>::empty() =~= g);
    }
    assert(whole_of(run, units, i + 1)[j] == woven(z, addrs, false, o, b, xs)) by {
        reveal(whole_next);
    }
    lemma_whole_shape(h, cfg, run, units, i + 1, j, x);
    lemma_tidy_put(h, cfg, ls[j], a, rest, x);
}

/// RFC 9002 §7.6 at a datagram: at each datagram of a transmit, every pair that persistent congestion saw in the acts in front of
/// it was seen in one run of packets, the form that the judging of lots answers for.
#[verifier::spinoff_prover]
pub proof fn lemma_seen_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, top: int, r: quic::api_spec::ld_run::LdRun, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        ({
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], old.slots[c].q.h3s.conn.ld);
            let chain = crate::recovered::chain_of(old, c, units[i]->Transmit_now, new).0;
            let (m, o) = (new.slots[c].addrs, e.steps.len() as int);
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& 0 <= top <= new.hist.len() - old.hist.len() + 1
            &&& top <= new.hist.len() - old.hist.len() ==> crate::rooms::ran(chain, top)
            &&& top == new.hist.len() - old.hist.len() + 1 ==> chain[top].h3s.conn.v_phase_spec() is Open
            &&& r == chain[top].h3s.conn.ld
            &&& starts_at(h, r, true, o, b, xs, m)
            &&& whole_of(run, units, i + 1)[j] == woven(r, m, true, o, b, xs)
        }),
        0 <= n <= led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.len() - led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.len(),
    ensures
        ({
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            let f = weave(r, new.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs, n);
            forall|to: Addr, p: int, q: int| #[trigger] persistent_seen(h, cfg, ls[j], f, to, p, q) ==> crate::home_judged::seen_in_run(h, cfg, ls[j], f, to, p, q)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (e, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_sent_premises(h, cfg, ls, run, units, i, c, x, top, r);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
    assert forall|k: int| 0 <= k < w.ls.len() implies (#[trigger] w.ls[k]).tp == ls[k].tp by {
        assert(life_grows(w.ls[k], w2.ls[k]));
    }
    lemma_tidy_upto(h, cfg, ls, run, units, i, j, x);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(all_judged(h, b)) by {
        reveal(judged_at);
        reveal(wholes);
    }
    let f = weave(r, m, true, e.steps.len() as int, b, xs, n);
    crate::home_fired::lemma_sent_looked(h, cfg, ls[j], b, xs, e, r, m, x, n);
    assert forall|to: Addr, p: int, q: int| #[trigger] persistent_seen(h, cfg, ls[j], f, to, p, q) implies crate::home_judged::seen_in_run(h, cfg, ls[j], f, to, p, q) by {
        lemma_seen_looked(h, cfg, ls[j], f, to, p, q);
    }
}

/// What a transmit of an open connection gives to the two lemmas of what it keeps (`home_fired::lemma_sent_looked`).
#[verifier::spinoff_prover]
proof fn lemma_sent_premises(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, top: int, r: quic::api_spec::ld_run::LdRun)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        ({
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], old.slots[c].q.h3s.conn.ld);
            let chain = crate::recovered::chain_of(old, c, units[i]->Transmit_now, new).0;
            let (m, o) = (new.slots[c].addrs, e.steps.len() as int);
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& 0 <= top <= new.hist.len() - old.hist.len() + 1
            &&& top <= new.hist.len() - old.hist.len() ==> crate::rooms::ran(chain, top)
            &&& top == new.hist.len() - old.hist.len() + 1 ==> chain[top].h3s.conn.v_phase_spec() is Open
            &&& r == chain[top].h3s.conn.ld
            &&& starts_at(h, r, true, o, b, xs, m)
            &&& whole_of(run, units, i + 1)[j] == woven(r, m, true, o, b, xs)
        }),
    ensures
        ({
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], old.slots[c].q.h3s.conn.ld);
            let (m, o) = (new.slots[c].addrs, e.steps.len() as int);
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& 0 <= j < w.ls.len()
            &&& crate::home::sync(h, cfg, ls[j], b, e.now_state(), 0, x)
            &&& b.len() > 0 && (b[0] is Opened || b[0] is Refused)
            &&& r.grew(e)
            &&& quic::api_spec::ld_run::sents(e.steps).len() == crate::recs::flights(h, b).len()
            &&& forall|u: int| 0 <= u < xs.len() ==> (#[trigger] xs[u]) is Sent
            &&& crate::home_fired::lots_between(r, o, xs)
            &&& forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked) && !(r.steps[v].act is Lost) && !(r.steps[v].act is Pto)
            &&& homebody(h, woven(r, m, true, o, b, xs), x)
            &&& crate::home_ack::apart_all(pkts(h, woven(r, m, true, o, b, xs)))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(old.slots.contains_key(c) && 0 <= j < w.ls.len()) by {
        reveal(unit_at);
        assert(w.who.dom().contains(c));
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
    assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
        assert(life_grows(w.ls[m], w2.ls[m]));
    }
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    let e = old.slots[c].q.h3s.conn.ld;
    let b = fs[j];
    assert(crate::home::sync(h, cfg, ls[j], b, e.now_state(), 0, x)) by {
        reveal(home_at);
        reveal(home_slot);
    }
    lemma_whole_shape(h, cfg, run, units, i, j, x);
    lemma_whole_shape(h, cfg, run, units, i + 1, j, x);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_whole_flights(h, w.ls, fs, j);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i + 1);
    lemma_told_last(h, old, w, c);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
    }
    crate::rooms::lemma_unit_lots(h, cfg, run, units, i, c, top);
}

/// RFC 9002 §6.2.4, §7.6: a transmit of an open connection keeps the life tidy, whatever its polls give up: recovery's history
/// `r`, the one that state `top` of the transmit's chain left, gives a lot up only before a datagram of the unit.
#[verifier::spinoff_prover]
proof fn lemma_tidy_sent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, top: int, r: quic::api_spec::ld_run::LdRun)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        tidy(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        all_judged(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (old, new) = (run[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], old.slots[c].q.h3s.conn.ld);
            let chain = crate::recovered::chain_of(old, c, units[i]->Transmit_now, new).0;
            let (m, o) = (new.slots[c].addrs, e.steps.len() as int);
            let (b, xs) = (whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& 0 <= top <= new.hist.len() - old.hist.len() + 1
            &&& top <= new.hist.len() - old.hist.len() ==> crate::rooms::ran(chain, top)
            &&& top == new.hist.len() - old.hist.len() + 1 ==> chain[top].h3s.conn.v_phase_spec() is Open
            &&& r == chain[top].h3s.conn.ld
            &&& starts_at(h, r, true, o, b, xs, m)
            &&& whole_of(run, units, i + 1)[j] == woven(r, m, true, o, b, xs)
        }),
    ensures
        tidy(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, new) = (run[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_sent_premises(h, cfg, ls, run, units, i, c, x, top, r);
    crate::home_fired::lemma_sent_tidy(h, cfg, ls[j], fs[j], xs, old.slots[c].q.h3s.conn.ld, r, new.slots[c].addrs, x);
}

/// A slot that was there and is open after the unit.
#[verifier::spinoff_prover]
proof fn lemma_tidy_old(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        tidy(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        all_judged(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        tidy(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(old.slots.contains_key(c) && new.slots.contains_key(c)) by {
        assert(w.who.dom().contains(c) && w2.who.dom().contains(c));
    }
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let quiet = loses_none(new.slots[c].q.h3s.conn.ld, o);
    lemma_whole_shape(h, cfg, run, units, i + 1, j, x);
    if u is Transmit && u->Transmit_slot == c {
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open && new.hist.len() >= old.hist.len()) by {
            lemma_unit_before(h, old, u, new, w, w2, c);
            assert(sent_ok(old, c, u->Transmit_now, new));
        }
        let kk = new.hist.len() - old.hist.len();
        let chain = crate::recovered::chain_of(old, c, u->Transmit_now, new).0;
        assert(sends_chain(old, c, u->Transmit_now, new, chain, crate::recovered::chain_of(old, c, u->Transmit_now, new).1)) by {
            let (c0, p0) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, u->Transmit_now, new, chain, paths);
            assert(sends_chain(old, c, u->Transmit_now, new, c0, p0));
        }
        lemma_judged_upto(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        lemma_open_starts(h, old, u, new, w, w2, fs, c);
        lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
        lemma_tidy_sent(h, cfg, ls, run, units, i, c, x, kk + 1, new.slots[c].q.h3s.conn.ld);
        reveal(tidy_on);
        return;
    }
    if !hears(old, u, new, c) {
        lemma_unit_quiet(old, u, new, c);
        reveal(gives_none);
    }
    if hears(old, u, new, c) || quiet {
        lemma_tidy_next(h, cfg, ls, run, units, i, c, x);
        reveal(tidy_on);
    } else {
        assert(u is Timer);
        let (now, rnd) = (u->Timer_now, u->Timer_rnd);
        let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api_spec::qs_step::timeout_step(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
        quictls::qsg::went::lemma_went_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
            reveal(quictls::qsg::went::still);
        }
        assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
            assert(life_grows(w.ls[m], w2.ls[m]));
        }
        let (e, xs) = crate::home_fired::lemma_timer_at(h, cfg, ls, run, units, i, c, x);
        crate::home_fired::lemma_timer_tidy_one(h, cfg, ls[j], old.slots[c], new.slots[c], fs[j], whole_of(run, units, i + 1)[j], old.last_now, x, e, xs);
    }
}

/// ... of a unit that the quiet and heard lemmas take.
#[verifier::spinoff_prover]
proof fn lemma_tidy_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        all_judged(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        hears(run[i], units[i], run[i + 1], c) || loses_none(run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
    ensures
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        tidy_on(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
        assert(life_grows(w.ls[m], w2.ls[m]));
    }
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    lemma_tally_upto(h, cfg, ls, run, units, i);
    lemma_owes_upto(h, cfg, ls, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    assert(old.hist.len() > 0 && old.hist[0] is Start);
    lemma_next_on(h, cfg, ls, old, u, new, w, w2, whole_of(run, units, i), c, x);
}

/// A slot that the unit made.
#[verifier::spinoff_prover]
proof fn lemma_tidy_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.ls.len(),
        tidy_on(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], Seq::empty(), whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    assert(old.hist.len() > 0 && old.hist[0] is Start);
    lemma_next_born(h, cfg, ls, old, u, new, w, w2, whole_of(run, units, i), c, x);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(new.slots.contains_key(c) && !old.slots.contains_key(c)) by {
        reveal(unit_at);
        assert(w2.who.dom().contains(c) && !w.who.dom().contains(c));
    }
    let ss = lemma_born_acts(old, u, new, w, w2, c);
}

/// A poll that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_tidy_ends(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        ends_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        j < led_of(run, units, i).0.ls.len() ==> tidy(h, cfg, ls[j], whole_of(run, units, i)[j]) && all_judged(h, whole_of(run, units, i)[j]),
    ensures
        tidy(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    let c = leader(w2, j);
    lemma_ends_shape(h, old, u, new, w, w2, fs, j);
    assert(new.slots.contains_key(c) && w2.who.contains_key(c)) by {
        assert(w2.who.dom().contains(c));
    }
    assert(ending_unit(old, new, c));
    let y = crate::home_end::lemma_transmit_ends(h, cfg, run, units, i, c);
    let m = w.ls[j].acts.len() as int;
    let top = if y.n <= m { 0 } else { y.n - m };
    let r = end_ld(old, u->Transmit_now, new, c);
    let chain = crate::recovered::chain_of(old, c, u->Transmit_now, new).0;
    assert(sends_chain(old, c, u->Transmit_now, new, chain, crate::recovered::chain_of(old, c, u->Transmit_now, new).1)) by {
        assert(sent_ok(old, c, u->Transmit_now, new));
        let (c0, p0) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, u->Transmit_now, new, chain, paths);
        assert(sends_chain(old, c, u->Transmit_now, new, c0, p0));
    }
    assert(chain[0] == old.slots[c].q);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_end_starts(h, old, u, new, w, w2, fs, c);
    lemma_tidy_sent(h, cfg, ls, run, units, i, c, x, top, r);
}

} // verus!
