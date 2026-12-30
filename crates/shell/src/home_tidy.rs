//! What one look lost stays looked and swept over a run (`master::lost_together`, `home_look::tidy`; RFC 9002 §6.1, §7.6), of the whole lives:
//! births, datagrams, pumps, clock reads, the timer and every other unit keep it, and so does a poll that gives no packet up.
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
#[cfg(verus_keep_ghost)]
use crate::home_judged::seen_in_run;
use crate::home::homebody;
use quic::route::ConnId;
use crate::home_rtt::*;
use crate::home_unit::*;
use crate::judged_run::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_put_shape};
#[cfg(verus_keep_ghost)]
use crate::woven::end_ld;
use crate::wrote::leader;
use quic::h3s_event::AppEvent;

verus! {

/// RFC 9002 §6.2.4, §7.6: what a transmit's poll of slot `c` keeps when it gives no packet up, to make room or as lost.
pub open spec fn send_keeps(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    &&& new.slots.contains_key(c) ==> loses_none(new.slots[c].q.h3s.conn.ld, o)
    &&& loses_none(end_ld(old, u->Transmit_now, new, c), o)
}

/// No poll of the run gives a packet up. The open arm: a poll that evicts.
#[verifier::opaque]
pub open spec fn sends_keep(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < units.len() && #[trigger] run[i].slots.contains_key(c) && units[i] is Transmit && units[i]->Transmit_slot == c ==> send_keeps(run[i], units[i], run[i + 1], c)
}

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
        sends_keep(run, units),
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
            lemma_tidy_ends(h, cfg, run, units, i, j, x, ls[j]);
        } else {
            let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
            let xs = w2.ls[j].acts.skip(n);
            lemma_put_shape(old, u, new, w, w2, fs, j);
            assert(whole_of(run, units, k)[j] == put_all(b, xs));
            lemma_tidy_put(h, cfg, ls[j], b, xs, x);
        }
    }
}

/// RFC 9002 §7.6, B.8: `lost_together`'s second arm. While no poll gives a packet up, what a life's whole acts show of persistent congestion,
/// losses of one look among them, is what their runs of losses alone show (`home_judged::seen_in_run`), which the controller's count answers for.
pub proof fn lemma_seen_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr, to: Addr, p: int, q: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
        sends_keep(run, units),
        persistent_seen(h, cfg, ls[j], whole_of(run, units, k)[j], to, p, q),
    ensures
        seen_in_run(h, cfg, ls[j], whole_of(run, units, k)[j], to, p, q),
{
    hide(server_ok_run);
    hide(whole_of);
    hide(led_of);
    lemma_tidy_upto(h, cfg, ls, run, units, k, j, x);
    assert(looked(h, cfg, ls[j], whole_of(run, units, k)[j])) by {
        reveal(tidy);
    }
    lemma_seen_looked(h, cfg, ls[j], whole_of(run, units, k)[j], to, p, q);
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
        sends_keep(run, units),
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
    if !hears(old, u, new, c) {
        lemma_unit_quiet(old, u, new, c);
        if u is Transmit && u->Transmit_slot == c {
            assert(send_keeps(old, u, new, c)) by {
                reveal(sends_keep);
            }
        }
    }
    lemma_whole_shape(h, cfg, run, units, i + 1, j, x);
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
proof fn lemma_tidy_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, l: Life)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        ends_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        sends_keep(run, units),
        j < led_of(run, units, i).0.ls.len() ==> tidy(h, cfg, l, whole_of(run, units, i)[j]) && all_judged(h, whole_of(run, units, i)[j]),
    ensures
        tidy(h, cfg, l, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let c = leader(w2, j);
    lemma_ends_shape(h, old, u, new, w, w2, fs, j);
    assert(new.slots.contains_key(c)) by {
        assert(w2.who.dom().contains(c));
    }
    assert(send_keeps(old, u, new, c)) by {
        reveal(sends_keep);
    }
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let r = end_ld(old, u->Transmit_now, new, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    lemma_more_quiet(old, u, new, w, w2, c);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Lost) by {
        assert(sent_or_said(xs[v]));
    }
    lemma_whole_shape(h, cfg, run, units, i + 1, j, x);
    assert(whole_of(run, units, i + 1)[j] == woven(r, new.slots[c].addrs, true, o, fs[j], xs));
    lemma_quiet_tidy(h, cfg, l, fs[j], xs, r, new.slots[c].addrs, true, o, x);
    reveal(tidy_on);
}

} // verus!
