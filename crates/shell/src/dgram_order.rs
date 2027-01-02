//! Every datagram of ours that stands before the reading of an Initial packet in a life's acts went before that packet's datagram came: a
//! connection reads an Initial in the unit that receives it, for a pump opens 1-RTT packets alone (quictls `qs_late::late`, RFC 9001
//! §5.7). By induction over the run. So a close that had room when the last packet came had it, whatever the order of the acts says
//! (`gone_fits::initial_room`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::kept;
use crate::heard_step::act_of;
use crate::judged_run::unit_at;
use crate::lives::*;
use crate::master::*;
use crate::outs::sent_acts;
use crate::strip::{blank, is_rec, lemma_place, lemma_place_order, strip};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_late::{app_only, late};
use quic::h3s_event::AppEvent;
use quic::route::SpecRoute;
use quictls::api_spec::qs_step::pump_step;
use quictls::glue::TlsCall;

verus! {

pub open spec fn opened_initial(x: Act) -> bool {
    x matches Act::Opened { p, .. } && p.kind is Initial
}

/// Of the acts `a`, at `n` events: every datagram of ours went below `n`, and each that stands before an Initial packet read went before
/// that packet's datagram.
#[verifier::opaque]
pub open spec fn ordered(a: Seq<Act>, n: int) -> bool {
    &&& forall|k: int| 0 <= k < a.len() ==> ((#[trigger] a[k]) matches Act::Sent { at, .. } ==> at < n)
    &&& forall|k: int, s: int| 0 <= k < s < a.len() && #[trigger] opened_initial(a[s]) ==> ((#[trigger] a[k]) matches Act::Sent { at, .. } ==> at
        < a[s]->Opened_at)
}

/// The same of `f`, which is `t` with recovery's acts: every datagram of ours that stands before the Initial packet read went before its
/// datagram.
pub(crate) proof fn lemma_went_before(t: Seq<Act>, f: Seq<Act>, n: int, s: int)
    requires
        ordered(t, n),
        strip(t) == strip(f),
        0 <= s < f.len(),
        opened_initial(f[s]),
    ensures
        forall|k: int| 0 <= k < s ==> ((#[trigger] f[k]) matches Act::Sent { at, .. } ==> at < f[s]->Opened_at),
{
    reveal(ordered);
    assert(!is_rec(f[s]));
    let v = lemma_place(t, f, s);
    assert(opened_initial(t[v]) && t[v]->Opened_at == f[s]->Opened_at);
    assert forall|k: int| 0 <= k < s implies ((#[trigger] f[k]) matches Act::Sent { at, .. } ==> at < f[s]->Opened_at) by {
        if f[k] is Sent {
            assert(!is_rec(f[k]));
            let u = lemma_place(t, f, k);
            lemma_place_order(t, f, k, s, u, v);
            assert(t[u] == f[k]);
        }
    }
}

/// What one append may hold: datagrams of ours below `m`, and an Initial packet only of the datagram `n` or after, with none of ours.
pub open spec fn appendable(xs: Seq<Act>, n: int, m: int) -> bool {
    &&& forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) matches Act::Sent { at, .. } ==> at < m)
    &&& forall|i: int| 0 <= i < xs.len() && #[trigger] opened_initial(xs[i]) ==> xs[i]->Opened_at >= n && forall|k: int|
        0 <= k < xs.len() ==> !((#[trigger] xs[k]) is Sent)
}

proof fn lemma_append(a: Seq<Act>, xs: Seq<Act>, n: int, m: int)
    requires
        ordered(a, n),
        n <= m,
        appendable(xs, n, m),
    ensures
        ordered(a + xs, m),
{
    reveal(ordered);
    let b = a + xs;
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> at < m) by {
        if k >= a.len() {
            assert(b[k] == xs[k - a.len()]);
        } else {
            assert(b[k] == a[k]);
        }
    }
    assert forall|k: int, s: int| 0 <= k < s < b.len() && #[trigger] opened_initial(b[s]) implies ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> at
        < b[s]->Opened_at) by {
        if s < a.len() {
            assert(b[s] == a[s] && b[k] == a[k]);
        } else {
            let i = s - a.len();
            assert(b[s] == xs[i]);
            assert(opened_initial(xs[i]));
            if k < a.len() {
                assert(b[k] == a[k]);
            } else {
                assert(b[k] == xs[k - a.len()]);
            }
        }
    }
}

/// No datagram of ours and no packet read.
pub open spec fn unread(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent) && !(xs[i] is Opened)
}

proof fn lemma_unread(a: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        ordered(a, n),
        unread(xs),
    ensures
        ordered(a + xs, n),
{
    lemma_append(a, xs, n, n);
}

/// What a log's entries are: no datagram of ours, and each packet read one of them, of the datagram `at`.
proof fn lemma_log_acts(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n,
        k <= log.len(),
    ensures
        ({
            let xs = log_acts(log, n, k, at, r, m);
            forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent) && (xs[i] matches Act::Opened { at: o, p, .. } ==> o == at
                && exists|j: int| n <= j < k && (#[trigger] log[j]) is Got && log[j]->Got_p == p)
        }),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k, at, r, m);
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Sent) && (xs[i] matches Act::Opened { at: o, p, .. } ==> o == at
            && exists|j: int| n <= j < k && (#[trigger] log[j]) is Got && log[j]->Got_p == p) by {
            if i < ys.len() {
                assert(xs[i] == ys[i]);
                if let Act::Opened { p, .. } = ys[i] {
                    let j = choose|j: int| n <= j < k - 1 && (#[trigger] log[j]) is Got && log[j]->Got_p == p;
                    assert(n <= j < k && log[j] is Got && log[j]->Got_p == p);
                }
            } else {
                assert(kept(log[k - 1]) && i == ys.len());
                if let Act::Opened { p, .. } = xs[i] {
                    assert(log[k - 1] is Got && log[k - 1]->Got_p == p);
                }
            }
        }
    }
}

proof fn lemma_reads_unread(at: ReadTo, a: Seq<Act>, x: int)
    ensures
        unread(reads_to(at, a, x)),
    decreases x,
{
    if x > 0 {
        lemma_reads_unread(at, a, x - 1);
    }
}

proof fn lemma_replies_unread(q: quictls::api_spec::qs_view::SpecQuicServer, a: Seq<Act>, x: int)
    ensures
        unread(replies_to(q, a, x)),
    decreases x,
{
    if x > 0 {
        lemma_replies_unread(q, a, x - 1);
    }
}

proof fn lemma_said_unread(
    p: Option<quictls::api_spec::qs_view::SpecQuicServer>,
    q: quictls::api_spec::qs_view::SpecQuicServer,
    a: Seq<Act>,
    at: Option<(int, Seq<u8>)>,
)
    ensures
        unread(said_acts(p, q, a, at)),
{
    lemma_reads_unread(read_now(q), a, all_ids());
    lemma_reads_unread(read_last(p, q), a, all_ids());
    lemma_replies_unread(q, a, all_ids());
}

/// Every life of `w` is in order at `n` events.
pub open spec fn all_ordered(w: World, n: int) -> bool {
    forall|j: int| 0 <= j < w.ls.len() ==> ordered((#[trigger] w.ls[j]).acts, n)
}

/// The history grows, and the unit is one that a server does.
proof fn lemma_unit_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        run[i].hist.len() <= run[i + 1].hist.len(),
        world_ok(run[i], led_of(run, units, i).0),
{
    hide(server_ok_run);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    assert(unit_ok(run[i], units[i], run[i + 1]));
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist) by {
        reveal(server_ok_run);
    }
}

/// What a pump logs opens no Initial packet.
proof fn lemma_pump_acts(old: SpecServer, u: Unit, new: SpecServer, l: Life, at: int, r: int, c: ConnId)
    requires
        u is Pump,
        unit_ok(old, u, new),
        c == pumped(old, u, new).0,
    ensures
        appendable(heard_more(l, old.slots[c].q.log, new.slots[c].q.log, at, r), old.hist.len() as int, old.hist.len() as int),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    crate::fed_once::lemma_pumped(old, u, new);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
    let (c1, ev, prog) = pumped(old, u, new);
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert(pump_step(q, now, rnd, q2, ev, prog));
    let (a, b) = (q.log, q2.log);
    assert(late(q.tls.cfg, q.tls.tp, a, b)) by {
        reveal(pump_step);
    }
    let xs = heard_more(l, a, b, at, r);
    lemma_log_acts(b, a.len() as int, b.len() as int, at, r, l.acts.len());
    assert forall|i: int| 0 <= i < xs.len() implies !opened_initial(#[trigger] xs[i]) by {
        if let Act::Opened { p, .. } = xs[i] {
            let j = choose|j: int| a.len() <= j < b.len() && (#[trigger] b[j]) is Got && b[j]->Got_p == p;
            reveal(late);
            assert(app_only(b[j]));
        }
    }
}

/// What the unit did to the connections keeps the order.
#[verifier::spinoff_prover]
proof fn lemma_moved_ordered(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        old.hist.len() <= new.hist.len(),
        all_ordered(w, old.hist.len() as int),
    ensures
        all_ordered(moved_next(old, u, new, w), new.hist.len() as int),
{
    reveal(moved_next);
    let w2 = moved_next(old, u, new, w);
    let (n, m) = (old.hist.len() as int, new.hist.len() as int);
    assert forall|j: int| 0 <= j < w2.ls.len() implies ordered((#[trigger] w2.ls[j]).acts, m) by {
        if j < w.ls.len() {
            let a = w.ls[j].acts;
            assert(ordered(a, n));
            let e = Seq::<Act>::empty();
            assert(a + e =~= a);
            lemma_append(a, e, n, m);
            match u {
                Unit::Observe { e: ev } if ev is Clock => {
                    if !over(w.ls[j]) {
                        lemma_append(a, seq![Act::Tick { at: n }], n, m);
                    }
                },
                Unit::Datagram { d, from, now, rnd } => {
                    let r = draw_ix(old.hist);
                    match shell_route(old, d, from) {
                        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
                            assert(w.who.dom().contains(c));
                            if j == w.who[c] {
                                let (p, q) = (old.slots[c].q.log, new.slots[c].q.log);
                                let xs = heard_more(w.ls[j], p, q, n, r);
                                lemma_log_acts(q, p.len() as int, q.len() as int, n, r, w.ls[j].acts.len());
                                lemma_append(a, xs, n, m);
                            }
                        },
                        _ => {},
                    }
                },
                Unit::Pump { .. } => {
                    let c = pumped(old, u, new).0;
                    crate::fed_once::lemma_pumped(old, u, new);
                    assert(w.who.dom().contains(c));
                    if j == w.who[c] {
                        let at = stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
                        let r = draw_ix(old.hist);
                        let xs = heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, at, r);
                        lemma_pump_acts(old, u, new, w.ls[j], at, r, c);
                        assert(appendable(xs, n, m));
                        lemma_append(a, xs, n, m);
                    }
                },
                Unit::Transmit { slot, now } => {
                    assert(old.slots.contains_key(slot));
                    assert(w.who.dom().contains(slot));
                    if j == w.who[slot] {
                        let xs = sent_acts(n, old.slots[slot].q, new.slots[slot].q, m - n, crate::sealed::unit_gens(old, slot, now, new));
                        lemma_append(a, xs, n, m);
                    }
                },
                Unit::Slot { c } if !new.slots.contains_key(c) => {
                    assert(old.slots.contains_key(c));
                    assert(w.who.dom().contains(c));
                    if j == w.who[c] {
                        lemma_append(a, seq![Act::Gone { at: n }], n, m);
                    }
                },
                _ => {},
            }
        } else {
            assert(u is Datagram);
            let d = u->Datagram_d;
            let c = new_slot(old, new);
            let q = new.slots[c].q.log;
            lemma_log_acts(q, 1, q.len() as int, n, draw_ix(old.hist), 0);
            let xs = w2.ls[j].acts;
            assert(xs == log_acts(q, 1, q.len() as int, n, draw_ix(old.hist), 0));
            reveal(ordered);
        }
    }
}

/// ... so of each life at the end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ordered_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= j < led_of(run, units, units.len() as int).0.ls.len(),
    ensures
        ordered(led_of(run, units, units.len() as int).0.ls[j].acts, run[units.len() as int].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    let n = units.len() as int;
    let (w, at) = (led_of(run, units, n).0, run[n].hist.len() as int);
    lemma_ordered_upto(h, cfg, run, units, n);
    assert(all_ordered(w, at));
    assert(ordered(w.ls[j].acts, at));
}

/// The order holds of every life at every view of a run.
pub(crate) proof fn lemma_ordered_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_ordered(led_of(run, units, k).0, run[k].hist.len() as int),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_ordered_upto(h, cfg, run, units, i);
        lemma_unit_of(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        let w1 = moved_next(old, u, new, w);
        lemma_moved_ordered(old, u, new, w);
        let w2 = acts_next(old, u, new, w);
        let m = new.hist.len() as int;
        assert(all_ordered(w2, m)) by {
            reveal(acts_next);
            if !(u is Transmit || u is Observe) {
                assert forall|j: int| 0 <= j < w2.ls.len() implies ordered((#[trigger] w2.ls[j]).acts, m) by {
                    assert(w2 == said_next(old, u, new, w1));
                    assert(ordered(w1.ls[j].acts, m));
                    if led(w1, j) {
                        let c = leader(w1, j);
                        let p = conn_in(old, c);
                        let at = taken_up(old, u, new);
                        lemma_said_unread(p, new.slots[c].q, w1.ls[j].acts, at);
                        lemma_unread(w1.ls[j].acts, said_acts(p, new.slots[c].q, w1.ls[j].acts, at), m);
                    }
                }
            }
        }
        crate::timely::lemma_filled_acts(run, units, i);
        let f = led_of(run, units, k).0;
        assert forall|j: int| 0 <= j < f.ls.len() implies ordered((#[trigger] f.ls[j]).acts, m) by {
            assert(f.ls[j].acts == w2.ls[j].acts);
            assert(ordered(w2.ls[j].acts, m));
        }
    } else {
        assert(led_of(run, units, 0).0.ls.len() == 0) by {
            reveal(crate::exact::led_of);
        }
    }
}

} // verus!
