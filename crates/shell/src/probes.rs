//! A probe that a space owes (RFC 9002 §6.2.4), through a unit: recovery owes none that the acts do not leave waiting for one (`late::probes_waited`),
//! so a packet it gives up to make room is one `master::lost_ok` allows. A unit whose timer did not fire keeps it datagram by datagram
//! (`lemma_woven_probing`), one whose timer did gets it at the PTO from the packets in flight (`lemma_fired_probing`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, decided, lemma_flew, sent_by};
use crate::home_ack::{flew_as, lemma_flown_pkt};
use crate::home_run::sent_or_said;
use crate::judged_run::{lemma_flights_marks, lemma_judged_range, lemma_nth_mono};
use crate::late::{lemma_probe_flies, given_too, lemma_evicted_room, lemma_given_add, lemma_given_on, lemma_probing_add, lemma_probing_on, lemma_room_add, probes_waited, room, unsent_in};
use crate::master::*;
use crate::judged_run::lemma_flights_cat;
use crate::outs::{lemma_chain_log, sent_acts};
use crate::recs::{acts_in, acts_rec, conn_rec, lemma_acts_on, lemma_conn_rec_on, lemma_rec_chain};
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::settling::tame;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::rfc_pto_time_and_space;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, lemma_sents_take};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::lemma_flying_has;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lemma_owed, lemma_sent_step, unfired};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lemma_unfired_none, lemma_unfired_trans};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_init, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
use quic::datagram::PathId;
use quic::route::ConnId;
use quic::api_spec::conn_view::SpecConn;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{lemma_grew_refl, lemma_grew_trans};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lemma_went_transmit;
use quic::payload::PacketKind;

verus! {

/// Recovery gave a packet up only between the datagrams of `xs`.
pub open spec fn evicts_between(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    forall|v: int| o <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Evicted ==> exists|m: int| 0 <= m <= xs.len() && sents(r.steps.take(v)).len()
        == flights(h, b).len() + (#[trigger] flights(h, xs.take(m))).len()
}

/// Where a packet was given up among the steps `i` to `j`, the acts `a` have room.
pub open spec fn steps_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, i: int, j: int, a: Seq<Act>) -> bool {
    forall|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Evicted ==> room(h, cfg, l, a)
}

/// ... among the steps of the `n`th of `xs`, counted from 1.
pub open spec fn act_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int) -> bool {
    steps_room(h, cfg, l, r, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n), put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]))
}

/// Before the `c`th packet in flight after `i` is sent, `c` are, if so many are.
proof fn lemma_nth_sents_all(r: LdRun, i: int, c: nat)
    requires
        0 <= i <= r.steps.len(),
        sents(r.steps.take(i)).len() + c <= sents(r.steps.take(r.steps.len() as int)).len(),
    ensures
        sents(r.steps.take(nth_mark(r.steps, true, i, c))).len() >= sents(r.steps.take(i)).len() + c,
    decreases r.steps.len() - i,
{
    let s = r.steps;
    if i < s.len() {
        lemma_sents_take(s, i);
        if !marks(s[i].act, true) {
            lemma_nth_sents_all(r, i + 1, c);
        } else if c > 0 {
            lemma_nth_sents_all(r, i + 1, (c - 1) as nat);
        }
    }
}

proof fn lemma_nth_sents_from(r: LdRun, o: int, v: int)
    requires
        0 <= o <= v <= r.steps.len(),
    ensures
        sents(r.steps.take(o)).len() <= sents(r.steps.take(v)).len(),
{
    lemma_sents_grow(r.steps, o, v);
}

/// What the `n`th of `xs` sent, among all that `b` and `xs` did.
proof fn lemma_nth_flown(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        1 <= n <= xs.len(),
    ensures
        ({
            let fs = flights(h, b) + flights(h, xs);
            let before = flights(h, b).len() + flights(h, xs.take(n - 1)).len();
            let mine = flights(h, seq![xs[n - 1]]).len();
            &&& before + mine <= fs.len()
            &&& fs.subrange(before as int, (before + mine) as int) == flights(h, seq![xs[n - 1]])
        }),
{
    let fs = flights(h, b) + flights(h, xs);
    let x = xs[n - 1];
    let before = flights(h, b).len() + flights(h, xs.take(n - 1)).len();
    let mine = flights(h, seq![x]).len();
    lemma_flights_marks(h, xs, n - 1);
    lemma_flights_marks(h, xs, n);
    let pre = flights(h, xs.take(n));
    assert(pre == flights(h, xs.take(n - 1)) + flights(h, seq![x]));
    assert(pre.is_prefix_of(flights(h, xs)));
    assert(fs.subrange(before as int, (before + mine) as int) =~= flights(h, seq![x])) by {
        assert forall|y: int| 0 <= y < mine implies #[trigger] fs.subrange(before as int, (before + mine) as int)[y] == flights(h, seq![x])[y] by {
            let z = flights(h, xs.take(n - 1)).len() + y;
            assert(flights(h, xs).take(pre.len() as int)[z] == flights(h, xs)[z]);
            assert(pre[z] == flights(h, seq![x])[y]);
        }
    }
}

/// The datagram `ps` probes `k`, and recovery has recorded it by the `v`th step: `k` owes no probe then.
proof fn lemma_paid(h: Seq<Ev>, r: LdRun, o: int, v: int, before: nat, x: Act, fs: Seq<Flown>, addrs: Map<PathId, Addr>, k: PacketKind)
    requires
        ld_ok(r),
        0 <= o <= v <= r.steps.len(),
        unfired(r, o),
        x is Sent,
        probed_in(x->Sent_ps, k),
        tied(sents(r.steps), fs, addrs),
        sents(r.steps.take(o)).len() <= before,
        before + flights(h, seq![x]).len() <= sents(r.steps.take(v)).len(),
        before + flights(h, seq![x]).len() <= fs.len(),
        fs.subrange(before as int, (before + flights(h, seq![x]).len()) as int) == flights(h, seq![x]),
    ensures
        r.at(v).v.probes_owed[sp(k)] == 0,
{
    let ps = x->Sent_ps;
    let at = x->Sent_at;
    let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames) && !path_probe(ps[i].frames);
    let p = ps[i];
    assert(elic(p)) by {
        let f = choose|f: int| 0 <= f < p.frames.len() && ack_eliciting(spec_frame_type(#[trigger] p.frames[f]));
    }
    assert(in_flight(p));
    let y = lemma_flying_has(ps, i);
    assert(flights(h, seq![x]) =~= flown(h[at], ps)) by {
        assert(seq![x].drop_last() =~= Seq::<Act>::empty());
        assert(seq![x].last() == x);
        reveal_with_fuel(flights, 2);
    }
    let g = before + y;
    assert(fs[g] == flown(h[at], ps)[y]) by {
        assert(fs.subrange(before as int, (before + flights(h, seq![x]).len()) as int)[y] == fs[g]);
    }
    assert(fs[g].p == p);
    let u = lemma_sent_step(r, v, g);
    reveal(tied);
    assert(recorded(sents(r.steps)[g], fs[g], addrs));
    assert(sents(r.steps.take(v))[g] == sents(r.steps)[g]) by {
        lemma_sents_grow(r.steps, v, r.steps.len() as int);
        assert(r.steps.take(r.steps.len() as int) =~= r.steps);
        assert(sents(r.steps).take(sents(r.steps.take(v)).len() as int)[g] == sents(r.steps)[g]);
    }
    let (rk, rr) = sents(r.steps)[g];
    assert(rk == k && !rr.path_datagram) by {
        assert(!quic::api_spec::ld_sent::on_path(p)) by {
            if quic::api_spec::ld_sent::on_path(p) {
                assert(quic::api_spec::ld_sent::path_alone(p));
                assert(path_probe(p.frames));
            }
        }
    }
    assert(u >= o) by {
        if u < o {
            lemma_sents_grow(r.steps, u + 1, o);
            lemma_sents_take(r.steps, u);
        }
    }
    reveal(unfired);
    assert(r.at(v).v.probes_owed[sp(k)] == 0) by {
        if r.at(v).v.probes_owed[sp(k)] > 0 {
            lemma_owed_back(r, u + 1, v, sp(k));
            lemma_owed(r, u, sp(k));
        }
    }
}

/// With no PTO, what a space owes it owed before.
proof fn lemma_owed_back(r: LdRun, i: int, j: int, x: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        0 <= x < 3,
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pto),
        r.at(j).v.probes_owed[x] > 0,
    ensures
        r.at(i).v.probes_owed[x] > 0,
    decreases j - i,
{
    if i < j {
        assert(!(r.steps[j - 1].act is Pto));
        lemma_owed(r, j - 1, x);
        lemma_owed_back(r, i, j - 1, x);
    }
}

/// Once the datagram `x` is recorded, the acts with it leave waiting every space that still owes a probe.
proof fn lemma_probing_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, r: LdRun, o: int, i: int, v: int, before: nat, fs: Seq<Flown>,
    addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= o <= i <= v <= r.steps.len(),
        unfired(r, o),
        sent_or_said(x),
        probes_waited(h, cfg, l, a, r.at(i)),
        a.len() > 0,
        tied(sents(r.steps), fs, addrs),
        sents(r.steps.take(o)).len() <= before,
        x is Sent ==> before + flights(h, seq![x]).len() <= sents(r.steps.take(v)).len() && before + flights(h, seq![x]).len() <= fs.len()
            && fs.subrange(before as int, (before + flights(h, seq![x]).len()) as int) == flights(h, seq![x]),
    ensures
        probes_waited(h, cfg, l, put(a, x), r.at(v)),
{
    reveal(unfired);
    lemma_probing_on(h, cfg, l, a, r, i, v);
    assert(!is_rec(x));
    assert(put(a, x) == a.push(moved(a, x)));
    if x is Sent {
        reveal(probes_waited);
        assert forall|k: PacketKind| #[trigger] r.at(v).v.probes_owed[sp(k)] > 0 implies unprobed(h, cfg, l, a.push(x), k) by {
            if probed_in(x->Sent_ps, k) {
                lemma_paid(h, r, o, v, before, x, fs, addrs, k);
            }
            assert(a.push(x).drop_last() =~= a);
            assert(a.push(x).last() == x);
        }
    } else {
        let y = moved(a, x);
        assert(!(y is Sent));
        assert(unsent_in(seq![y]));
        lemma_probing_add(h, cfg, l, a, seq![y], r.at(v));
        assert(a.push(y) =~= a + seq![y]);
    }
}

/// `b`, probing where the unit began, stays so datagram by datagram, and has room wherever a packet was given up.
pub proof fn lemma_weave_probing(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        0 <= n <= xs.len(),
        unfired(r, o),
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v]),
        !tx ==> flights(h, xs).len() == 0,
        tied(sents(r.steps), flights(h, b) + flights(h, xs), addrs),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        probes_waited(h, cfg, l, b, r.at(o)),
        given_too(h, cfg, l, b, r.at(o)),
        evicts_between(h, r, o, b, xs),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n);
            let j = stop(r, tx, o, xs, n);
            &&& o <= j <= r.steps.len()
            &&& a.len() > 0
            &&& probes_waited(h, cfg, l, a, r.at(j))
            &&& given_too(h, cfg, l, a, r.at(o))
            &&& steps_room(h, cfg, l, r, o, stop(r, tx, o, xs, 0), b)
            &&& forall|m: int| 1 <= m <= n ==> #[trigger] act_room(h, cfg, l, r, addrs, tx, o, b, xs, m)
        }),
    decreases n,
{
    let fs = flights(h, b) + flights(h, xs);
    let s = r.steps;
    let j = stop(r, tx, o, xs, n);
    lemma_nth_mono(s, tx, o, 0, marks_in(xs, tx, n));
    lemma_nth_mono(s, tx, o, 0, 0);
    reveal(unfired);
    if n == 0 {
        let j0 = stop(r, tx, o, xs, 0);
        let ys = run_acts(r, addrs, o, j0);
        lemma_steps_rec(r, addrs, o, j0);
        lemma_rec_unsent(ys);
        assert(weave(r, addrs, tx, o, b, xs, 0) == b + ys);
        lemma_probing_on(h, cfg, l, b, r, o, j0);
        lemma_probing_add(h, cfg, l, b, ys, r.at(j0));
        lemma_given_add(h, cfg, l, b, ys, r.at(o));
        assert forall|v: int| o <= v < j0 && (#[trigger] r.steps[v]).act is Evicted implies room(h, cfg, l, b) by {
            lemma_probing_on(h, cfg, l, b, r, o, v);
            lemma_given_on(h, cfg, l, b, r, o, v);
            lemma_evicted_room(h, cfg, l, b, r, v);
        }
    } else {
        lemma_weave_probing(h, cfg, l, r, addrs, tx, o, b, xs, n - 1);
        lemma_act_probing(h, cfg, l, r, addrs, tx, o, b, xs, n);
    }
}

/// The `n`th datagram, and the steps after it up to the next.
#[verifier::spinoff_prover]
proof fn lemma_act_probing(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        1 <= n <= xs.len(),
        unfired(r, o),
        forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v]),
        !tx ==> flights(h, xs).len() == 0,
        tied(sents(r.steps), flights(h, b) + flights(h, xs), addrs),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        evicts_between(h, r, o, b, xs),
        o <= stop(r, tx, o, xs, n - 1) <= r.steps.len(),
        weave(r, addrs, tx, o, b, xs, n - 1).len() > 0,
        probes_waited(h, cfg, l, weave(r, addrs, tx, o, b, xs, n - 1), r.at(stop(r, tx, o, xs, n - 1))),
        given_too(h, cfg, l, weave(r, addrs, tx, o, b, xs, n - 1), r.at(o)),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n);
            let j = stop(r, tx, o, xs, n);
            &&& o <= j <= r.steps.len()
            &&& a.len() > 0
            &&& probes_waited(h, cfg, l, a, r.at(j))
            &&& given_too(h, cfg, l, a, r.at(o))
            &&& act_room(h, cfg, l, r, addrs, tx, o, b, xs, n)
        }),
{
    hide(unprobed);
    hide(discarded);
    let fs = flights(h, b) + flights(h, xs);
    let s = r.steps;
    let j = stop(r, tx, o, xs, n);
    lemma_nth_mono(s, tx, o, 0, marks_in(xs, tx, n));
    reveal(unfired);
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let x = xs[n - 1];
        let i = stop(r, tx, o, xs, n - 1);
        let a1 = put(a, x);
        assert(sent_or_said(x));
        assert(!is_rec(x));
        assert(a1 == a.push(moved(a, x)));
        lemma_nth_mono(s, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
        let ys = run_acts(r, addrs, i, j);
        lemma_steps_rec(r, addrs, i, j);
        lemma_rec_unsent(ys);
        assert(weave(r, addrs, tx, o, b, xs, n) == a1 + ys);
        assert(tame(moved(a, x))) by {
            lemma_said_tame(a, x);
        }
        lemma_given_add(h, cfg, l, a, seq![moved(a, x)], r.at(o));
        assert(a1 =~= a + seq![moved(a, x)]);
        lemma_given_add(h, cfg, l, a1, ys, r.at(o));
        // What `x` sent, among all that were.
        let before = flights(h, b).len() + flights(h, xs.take(n - 1)).len();
        let mine = flights(h, seq![x]).len();
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_marks(h, xs, n);
        lemma_nth_flown(h, b, xs, n);
        assert(sents(s.take(s.len() as int)).len() == fs.len()) by {
            assert(s.take(s.len() as int) =~= s);
            reveal(tied);
        }
        // The steps at which `x` is recorded in full.
        assert forall|v: int| i <= v <= j && (x is Sent ==> before + mine <= sents(r.steps.take(v)).len()) implies #[trigger] probes_waited(h, cfg, l, a1,
            r.at(v)) by {
            lemma_probing_put(h, cfg, l, a, x, r, o, i, v, before, fs, addrs);
        }
        assert(x is Sent ==> before + mine <= sents(r.steps.take(j)).len()) by {
            if x is Sent && !tx {
                lemma_nth_sents_from(r, o, j);
            } else if x is Sent {
                assert(before + mine == flights(h, b).len() + marks_in(xs, true, n));
                lemma_nth_sents_all(r, o, marks_in(xs, tx, n));
            }
        }
        assert(probes_waited(h, cfg, l, a1, r.at(j)));
        lemma_probing_add(h, cfg, l, a1, ys, r.at(j));
        assert forall|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Evicted implies room(h, cfg, l, a1) by {
            if x is Sent && !tx {
                lemma_nth_sents_from(r, o, v);
            } else if x is Sent {
                lemma_after_mark(r, o, v, i, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
                let m = choose|m: int| 0 <= m <= xs.len() && sents(r.steps.take(v)).len() == flights(h, b).len() + (#[trigger] flights(h, xs.take(m))).len();
                lemma_flights_marks(h, xs, m);
                lemma_marks_mono(xs, tx, m, n - 1);
                lemma_marks_mono(xs, tx, n, m);
                assert(before + mine <= sents(r.steps.take(v)).len());
            }
            assert(probes_waited(h, cfg, l, a1, r.at(v)));
            lemma_given_add(h, cfg, l, a, seq![moved(a, x)], r.at(o));
            lemma_given_on(h, cfg, l, a1, r, o, v);
            lemma_evicted_room(h, cfg, l, a1, r, v);
        }
        assert(act_room(h, cfg, l, r, addrs, tx, o, b, xs, n));
}

/// ... and after the last: what the unit ends with probes, and has room where a packet was given up after the last datagram's first record.
pub proof fn lemma_woven_probing(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        unfired(r, o),
        b.len() > 0,
        forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v]),
        !tx ==> flights(h, xs).len() == 0,
        tied(sents(r.steps), flights(h, b) + flights(h, xs), addrs),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        probes_waited(h, cfg, l, b, r.at(o)),
        given_too(h, cfg, l, b, r.at(o)),
        evicts_between(h, r, o, b, xs),
    ensures
        probes_waited(h, cfg, l, woven(r, addrs, tx, o, b, xs), r.now_state()),
        steps_room(h, cfg, l, r, o, stop(r, tx, o, xs, 0), b),
        forall|m: int| 1 <= m <= xs.len() ==> #[trigger] act_room(h, cfg, l, r, addrs, tx, o, b, xs, m),
        steps_room(h, cfg, l, r, stop(r, tx, o, xs, xs.len() as int), r.steps.len() as int, weave(r, addrs, tx, o, b, xs, xs.len() as int)),
{
    let n = xs.len() as int;
    lemma_weave_probing(h, cfg, l, r, addrs, tx, o, b, xs, n);
    let a = weave(r, addrs, tx, o, b, xs, n);
    let j = stop(r, tx, o, xs, n);
    let k = r.steps.len() as int;
    let ys = run_acts(r, addrs, j, k);
    lemma_steps_rec(r, addrs, j, k);
    lemma_rec_unsent(ys);
    reveal(unfired);
    lemma_probing_on(h, cfg, l, a, r, j, k);
    lemma_probing_add(h, cfg, l, a, ys, r.at(k));
    assert(woven(r, addrs, tx, o, b, xs) == a + ys);
    assert(r.at(k) == r.now_state());
    assert forall|v: int| j <= v < k && (#[trigger] r.steps[v]).act is Evicted implies room(h, cfg, l, a) by {
        lemma_probing_on(h, cfg, l, a, r, j, v);
        lemma_given_on(h, cfg, l, a, r, o, v);
        lemma_evicted_room(h, cfg, l, a, r, v);
    }
}

proof fn lemma_rec_unsent(ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        unsent_in(ys),
        forall|i: int| 0 <= i < ys.len() ==> tame(#[trigger] ys[i]),
{
    assert forall|i: int| 0 <= i < ys.len() implies ((#[trigger] ys[i]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) && tame(ys[i]) by {
        assert(is_rec(ys[i]));
    }
}

proof fn lemma_said_tame(a: Seq<Act>, x: Act)
    requires
        sent_or_said(x),
    ensures
        tame(moved(a, x)),
{
}

proof fn lemma_marks_mono(xs: Seq<Act>, tx: bool, n: int, m: int)
    ensures
        n <= m ==> marks_in(xs, tx, n) <= marks_in(xs, tx, m),
    decreases m,
{
    if n < m && m > 0 {
        lemma_marks_mono(xs, tx, n, m - 1);
    }
}

/// Short of the end, the `c`th mark is one.
proof fn lemma_marked(s: Seq<LdStep>, tx: bool, i: int, c: nat)
    requires
        0 <= i <= s.len(),
        nth_mark(s, tx, i, c) < s.len(),
    ensures
        marks(s[nth_mark(s, tx, i, c)].act, tx),
    decreases s.len() - i,
{
    if i < s.len() {
        if !marks(s[i].act, tx) {
            lemma_marked(s, tx, i + 1, c);
        } else if c > 0 {
            lemma_marked(s, tx, i + 1, (c - 1) as nat);
        }
    }
}

/// A step after the `c`th mark that marks nothing comes after that many sends and one more, if a later mark there is.
proof fn lemma_after_mark(r: LdRun, o: int, v: int, i: int, c: nat, d: nat)
    requires
        0 <= o <= r.steps.len(),
        i == nth_mark(r.steps, true, o, c),
        i <= v < nth_mark(r.steps, true, o, d),
        c < d,
        !(r.steps[v].act is Sent),
        sents(r.steps.take(o)).len() + d <= sents(r.steps.take(r.steps.len() as int)).len(),
    ensures
        sents(r.steps.take(v)).len() > sents(r.steps.take(o)).len() + c,
{
    lemma_nth_mono(r.steps, true, o, c, d);
    lemma_marked(r.steps, true, o, c);
    assert(i < v);
    lemma_nth_sents_all(r, o, c);
    lemma_sents_take(r.steps, i);
    lemma_sents_grow(r.steps, i + 1, v);
}

/// All that `home_run::lemma_quiet_slot` needs of a unit's probes: what it ends with probes, and has room wherever a packet was given up.
pub open spec fn roomed(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& probes_waited(h, cfg, l, woven(r, addrs, tx, o, b, xs), r.now_state())
    &&& steps_room(h, cfg, l, r, o, stop(r, tx, o, xs, 0), b)
    &&& forall|m: int| 1 <= m <= xs.len() ==> #[trigger] act_room(h, cfg, l, r, addrs, tx, o, b, xs, m)
    &&& steps_room(h, cfg, l, r, stop(r, tx, o, xs, xs.len() as int), r.steps.len() as int, weave(r, addrs, tx, o, b, xs, xs.len() as int))
}

/// What a unit weaves in, sending nothing, follows `b` and sends nothing.
proof fn lemma_weave_tail(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int) -> (t: Seq<Act>)
    requires
        0 <= n <= xs.len(),
        b.len() > 0,
        unsent_in(xs),
    ensures
        weave(r, addrs, tx, o, b, xs, n) == b + t,
        unsent_in(t),
    decreases n,
{
    if n == 0 {
        let j = stop(r, tx, o, xs, 0);
        let ys = run_acts(r, addrs, o, j);
        lemma_steps_rec(r, addrs, o, j);
        lemma_rec_unsent(ys);
        ys
    } else {
        let t = lemma_weave_tail(r, addrs, tx, o, b, xs, n - 1);
        let a = b + t;
        let x = xs[n - 1];
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        let ys = run_acts(r, addrs, i, j);
        lemma_steps_rec(r, addrs, i, j);
        lemma_rec_unsent(ys);
        let u = if is_rec(x) {
            t
        } else {
            t.push(moved(a, x))
        };
        assert(put(a, x) =~= b + u);
        assert(x matches Act::Sent { ps, .. } ==> flying(ps).len() == 0);
        assert(unsent_in(u)) by {
            assert forall|v: int| 0 <= v < u.len() implies ((#[trigger] u[v]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) by {
                if v < t.len() {
                    assert(u[v] == t[v]);
                }
            }
        }
        assert(weave(r, addrs, tx, o, b, xs, n) =~= b + (u + ys));
        assert(unsent_in(u + ys)) by {
            assert forall|v: int| 0 <= v < (u + ys).len() implies ((#[trigger] (u + ys)[v]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) by {
                if v < u.len() {
                    assert((u + ys)[v] == u[v]);
                } else {
                    assert((u + ys)[v] == ys[v - u.len()]);
                }
            }
        }
        u + ys
    }
}

/// A unit that neither sends nor lets a timer fire.
pub proof fn lemma_probing_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        unfired(r, o),
        b.len() > 0,
        unsent_in(xs),
        probes_waited(h, cfg, l, b, r.at(o)),
    ensures
        probes_waited(h, cfg, l, woven(r, addrs, tx, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let t = lemma_weave_tail(r, addrs, tx, o, b, xs, n);
    let j = stop(r, tx, o, xs, n);
    let ys = run_acts(r, addrs, j, k);
    lemma_steps_rec(r, addrs, j, k);
    lemma_rec_unsent(ys);
    assert(woven(r, addrs, tx, o, b, xs) =~= b + (t + ys));
    assert(unsent_in(t + ys)) by {
        assert forall|v: int| 0 <= v < (t + ys).len() implies ((#[trigger] (t + ys)[v]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) by {
            if v < t.len() {
                assert((t + ys)[v] == t[v]);
            } else {
                assert((t + ys)[v] == ys[v - t.len()]);
            }
        }
    }
    reveal(unfired);
    lemma_probing_on(h, cfg, l, b, r, o, k);
    lemma_probing_add(h, cfg, l, b, t + ys, r.at(k));
    assert(r.at(k) == r.now_state());
}

/// A connection just made owes no probe.
pub proof fn lemma_probing_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun)
    requires
        ld_ok(r),
        unfired(r, 0),
    ensures
        probes_waited(h, cfg, l, a, r.now_state()),
{
    reveal(probes_waited);
    assert forall|k: PacketKind| #[trigger] r.now_state().v.probes_owed[sp(k)] > 0 implies unprobed(h, cfg, l, a, k) by {
        let n = r.steps.len() as int;
        reveal(unfired);
        assert(r.at(n) == r.now_state());
        lemma_owed_back(r, 0, n, sp(k));
        assert(r.at(0) == ld_init(r.first));
    }
}

/// A packet in flight of a space in use, undecided, is one the space waits on.
proof fn lemma_in_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, addrs: Map<PathId, Addr>, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        sent_by(h, a, r, i, fs, addrs),
        agrees(a, r, i),
        given_too(h, cfg, l, a, r.at(i)),
        r.at(i).fl[sp(k)].len() > 0,
        r.at(i + 1).v.space_gen[sp(k)] == 0,
    ensures
        in_wait(h, cfg, l, a, k),
{
    reveal(agrees);
    let pn = r.at(i).fl[sp(k)][0].pn;
    assert(holds(r.at(i).fl[sp(k)], pn));
    lemma_flew(h, a, r, i, fs, addrs, k, pn);
    let f = choose|f: int| 0 <= f < flights(h, a).len() && (#[trigger] flights(h, a)[f]).p.kind == k && flights(h, a)[f].p.pn == pn && elic(flights(h, a)[f].p);
    let j = lemma_flown_pkt(h, a, f);
    assert(!decided(a, k, pn));
    assert(!discarded(h, cfg, l, a, k)) by {
        if discarded(h, cfg, l, a, k) {
            reveal(given_too);
            assert(given_up(r.at(i), k));
            lemma_gone_range(r, i, i + 1, k);
        }
    }
    let x = pkts(h, a)[j];
    assert(x.k == k && x.pn == pn && x.eliciting && outstanding(h, cfg, l, a, x));
}

/// Steps that send nothing: a PTO among them leaves a probe owed to no space but the one it expired of and those with a packet in flight.
pub proof fn lemma_fired_probing(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, fs: Seq<Flown>, j: int)
    requires
        ld_ok(r),
        0 <= o <= j <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sent),
        sent_by(h, a, r, o, fs, addrs),
        all_judged(h, a),
        agrees(a, r, o),
        probes_waited(h, cfg, l, a, r.at(o)),
        given_too(h, cfg, l, a, r.at(o)),
    ensures
        probes_waited(h, cfg, l, a + run_acts(r, addrs, o, j), r.at(j)),
    decreases j - o,
{
    if j == o {
        assert(a + run_acts(r, addrs, o, j) =~= a);
    } else {
        let i = j - 1;
        lemma_fired_probing(h, cfg, l, r, addrs, o, a, fs, i);
        let zs = run_acts(r, addrs, o, i);
        let b = a + zs;
        let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
        assert(a + run_acts(r, addrs, o, j) =~= b + ys);
        lemma_unsent_sents(r, o, i);
        assert(sent_by(h, a, r, i, fs, addrs));
        lemma_judged_range(h, a, r, addrs, o, i, fs, addrs);
        lemma_steps_rec(r, addrs, o, i);
        lemma_rec_unsent(zs);
        lemma_given_add(h, cfg, l, a, zs, r.at(o));
        lemma_given_on(h, cfg, l, b, r, o, i);
        assert(sent_by(h, b, r, i, fs, addrs));
        assert(run_acts(r, addrs, i, j) =~= ys) by {
            reveal_with_fuel(run_acts, 2);
        }
        lemma_steps_rec(r, addrs, i, j);
        lemma_rec_unsent(ys);
        quic::api_spec::ld_thm::lemma_at(r, i);
        if r.steps[i].act is Pto {
            reveal(probes_waited);
            let e = r.steps[i].act->Pto_e;
            assert forall|k: PacketKind| #[trigger] r.at(j).v.probes_owed[sp(k)] > 0 implies unprobed(h, cfg, l, b + ys, k) by {
                lemma_owed(r, i, sp(k));
                let y = rfc_pto_time_and_space(r.at(i).v, e)->Some_0;
                assert(ys =~= seq![Act::Pto { k: y.1 }]);
                assert(b + ys =~= b.push(Act::Pto { k: y.1 }));
                assert(b.push(Act::Pto { k: y.1 }).drop_last() =~= b);
                if !(r.at(i).v.probes_owed[sp(k)] > 0) && sp(y.1) != sp(k) {
                    lemma_in_wait(h, cfg, l, b, r, i, fs, addrs, k);
                }
                if sp(y.1) == sp(k) {
                    assert(y.1 == k);
                }
            }
        } else {
            lemma_probing_add(h, cfg, l, b, ys, r.at(i));
            reveal(probes_waited);
            assert forall|k: PacketKind| #[trigger] r.at(j).v.probes_owed[sp(k)] > 0 implies unprobed(h, cfg, l, b + ys, k) by {
                lemma_owed(r, i, sp(k));
                assert(r.at(i).v.probes_owed[sp(k)] > 0);
            }
        }
    }
}

proof fn lemma_unsent_sents(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sent),
    ensures
        sents(r.steps.take(j)) == sents(r.steps.take(i)),
    decreases j - i,
{
    if i < j {
        lemma_unsent_sents(r, i, j - 1);
        lemma_sents_take(r.steps, j - 1);
        assert(!(r.steps[j - 1].act is Sent));
        assert(sents(r.steps.take(j - 1)) + Seq::empty() =~= sents(r.steps.take(j - 1)));
    }
}

/// A timer's unit: it marks nothing, sends nothing and gives no packet up.
pub proof fn lemma_fired_roomed(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, a: Seq<Act>, xs: Seq<Act>, fs: Seq<Flown>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sent) && !(r.steps[v].act is Named) && !(r.steps[v].act is Evicted),
        sent_by(h, a, r, o, fs, addrs),
        all_judged(h, a),
        agrees(a, r, o),
        probes_waited(h, cfg, l, a, r.at(o)),
        given_too(h, cfg, l, a, r.at(o)),
        a.len() > 0,
        flights(h, xs).len() == 0,
    ensures
        roomed(h, cfg, l, r, addrs, false, o, a, xs),
{
    let k = r.steps.len() as int;
    let n = xs.len() as int;
    let ys = run_acts(r, addrs, o, k);
    assert forall|v: int| o <= v < r.steps.len() implies !marks((#[trigger] r.steps[v]).act, false) by {}
    lemma_none_flown(h, xs);
    crate::home_fired::lemma_woven_timed(r, addrs, false, o, a, xs);
    lemma_fired_probing(h, cfg, l, r, addrs, o, a, fs, k);
    lemma_put_all_tail(a + ys, xs);
    let t = put_all(a + ys, xs).skip((a + ys).len() as int);
    lemma_probing_add(h, cfg, l, a + ys, t, r.at(k));
    assert(r.at(k) == r.now_state());
    assert forall|m: int| 1 <= m <= n implies #[trigger] act_room(h, cfg, l, r, addrs, false, o, a, xs, m) by {
        lemma_nth_mono(r.steps, false, o, 0, marks_in(xs, false, m - 1));
        lemma_nth_mono(r.steps, false, o, 0, marks_in(xs, false, m));
    }
    lemma_nth_mono(r.steps, false, o, 0, marks_in(xs, false, 0));
    lemma_nth_mono(r.steps, false, o, 0, marks_in(xs, false, n));
}

/// Acts that sent no packet in flight.
pub proof fn lemma_none_flown(h: Seq<Ev>, xs: Seq<Act>)
    requires
        flights(h, xs).len() == 0,
    ensures
        unsent_in(xs),
{
    assert forall|i: int| 0 <= i < xs.len() implies ((#[trigger] xs[i]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) by {
        lemma_flights_marks(h, xs, i);
        lemma_flights_marks(h, xs, i + 1);
        lemma_marks_mono(xs, true, i + 1, xs.len() as int);
        lemma_flights_marks(h, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// With nothing sent in flight, every packet was given up between the same two datagrams.
pub proof fn lemma_evicts_unsent(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, addrs: Map<PathId, Addr>)
    requires
        0 <= o <= r.steps.len(),
        tied(sents(r.steps), flights(h, b) + flights(h, xs), addrs),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        flights(h, xs).len() == 0,
    ensures
        evicts_between(h, r, o, b, xs),
{
    reveal(tied);
    assert forall|v: int| o <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Evicted implies exists|m: int| 0 <= m <= xs.len()
        && sents(r.steps.take(v)).len() == flights(h, b).len() + (#[trigger] flights(h, xs.take(m))).len() by {
        lemma_sents_grow(r.steps, o, v);
        lemma_sents_grow(r.steps, v, r.steps.len() as int);
        assert(r.steps.take(r.steps.len() as int) =~= r.steps);
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, xs.take(0)).len() == 0);
    }
}

proof fn lemma_put_all_tail(b: Seq<Act>, xs: Seq<Act>)
    requires
        unsent_in(xs),
    ensures
        b.len() <= put_all(b, xs).len(),
        put_all(b, xs) == b + put_all(b, xs).skip(b.len() as int),
        unsent_in(put_all(b, xs).skip(b.len() as int)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(b + b.skip(b.len() as int) =~= b);
    } else {
        let ws = xs.drop_last();
        assert(unsent_in(ws)) by {
            assert forall|v: int| 0 <= v < ws.len() implies ((#[trigger] ws[v]) matches Act::Sent { ps, .. } ==> flying(ps).len() == 0) by {
                assert(ws[v] == xs[v]);
            }
        }
        lemma_put_all_tail(b, ws);
        let p = put_all(b, ws);
        let q = put_all(b, xs);
        let x = xs.last();
        assert(q == put(p, x));
        assert(xs[xs.len() - 1] matches Act::Sent { ps, .. } ==> flying(ps).len() == 0);
        assert(b + q.skip(b.len() as int) =~= q) by {
            assert(q.take(b.len() as int) =~= b) by {
                assert(p.take(b.len() as int) =~= b);
            }
        }
        assert forall|v: int| 0 <= v < q.skip(b.len() as int).len() implies ((#[trigger] q.skip(b.len() as int)[v]) matches Act::Sent { ps, .. }
            ==> flying(ps).len() == 0) by {
            if v < p.len() - b.len() {
                assert(q.skip(b.len() as int)[v] == p.skip(b.len() as int)[v]);
            }
        }
    }
}

/// A transmit's datagrams give a packet up only between them.
#[verifier::spinoff_prover]
proof fn lemma_chain_evicts(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= i <= new.hist.len() - old.hist.len(),
        chain[i].h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (e, r) = (old.slots[c].q.h3s.conn.ld, chain[i].h3s.conn.ld);
            &&& r.grew(e)
            &&& unfired(r, e.steps.len() as int)
            &&& forall|v: int| e.steps.len() <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Evicted ==> exists|m: int|
                0 <= m <= i && (#[trigger] chain[m]).h3s.conn.v_phase_spec() is Open && sents(r.steps.take(v)) == sents(chain[m].h3s.conn.ld.steps)
        }),
    decreases i,
{
    let e = old.slots[c].q.h3s.conn.ld;
    if i == 0 {
        lemma_grew_refl(e);
        lemma_unfired_none(e, e.steps.len() as int);
    } else {
        let k = i - 1;
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        lemma_went_transmit(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        lemma_chain_evicts(old, c, now, new, chain, paths, k);
        lemma_evicts_step(e, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
        lemma_unfired_trans(e, chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
        let (p, r) = (chain[k].h3s.conn.ld, chain[i].h3s.conn.ld);
        assert forall|v: int| e.steps.len() <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Evicted implies exists|m: int|
            0 <= m <= i && (#[trigger] chain[m]).h3s.conn.v_phase_spec() is Open && sents(r.steps.take(v)) == sents(chain[m].h3s.conn.ld.steps) by {
            if v >= p.steps.len() {
                assert(chain[k].h3s.conn.v_phase_spec() is Open);
            } else {
                assert(r.steps[v] == p.steps[v] && r.steps.take(v) =~= p.steps.take(v));
                assert(p.steps[v].act is Evicted);
                let m = choose|m: int| 0 <= m <= k && (#[trigger] chain[m]).h3s.conn.v_phase_spec() is Open && sents(p.steps.take(v)) == sents(chain[m].h3s.conn.ld.steps);
                assert(chain[m].h3s.conn.v_phase_spec() is Open);
            }
        }
    }
}

/// The history of a poll has the one before it in front.
proof fn lemma_evicts_step(e: LdRun, p: LdRun, r: LdRun)
    requires
        p.grew(e),
        calm(p, r),
    ensures
        r.grew(e),
        r.grew(p),
        e.steps.len() <= p.steps.len() <= r.steps.len(),
        r.steps.take(p.steps.len() as int) == p.steps,
{
    reveal(calm);
    lemma_grew_trans(e, p, r);
    reveal(LdRun::grew);
}

/// A transmit unit, with the acts of its life.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_evicts(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, b: Seq<Act>, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        now == old.last_now,
        old.hist.is_prefix_of(new.hist),
        conn_rec(old.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        acts_rec(old.hist, a),
        acts_in(old.hist, a),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        sents(old.slots[c].q.h3s.conn.ld.steps).len() == flights(h, b).len(),
    ensures
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        new.slots[c].q.h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld),
        evicts_between(h, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, b,
            sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs)),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let (n, q0, q1, k) = (old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len());
    let xs = sent_acts(n, q0, q1, k, gs);
    let (e, p, r) = (q0.h3s.conn.ld, chain[k].h3s.conn.ld, q1.h3s.conn.ld);
    assert(a.take(a.len() as int) =~= a);
    lemma_conn_rec_on(old.hist, new.hist, a, a, q0, q0, old.slots[c].addrs, old.slots[c].addrs, now, now);
    lemma_acts_on(old.hist, new.hist, a, a);
    lemma_told_len(new.hist, a, q0.h3s.conn, old.slots[c].addrs, now);
    lemma_len_free(new.hist, h, a);
    lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
    if chain[k + 1] != chain[k] {
        lemma_went_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    assert(q1 == chain[k + 1]);
    assert(q1.h3s.conn.v_out_log() == chain[k].h3s.conn.v_out_log());
    assert(chain[k].h3s.conn.v_phase_spec() is Open);
    lemma_chain_evicts(old, c, now, new, chain, paths, k);
    if chain[k + 1] != chain[k] {
        lemma_evicts_step(e, p, r);
        lemma_unfired_trans(e, p, r);
    } else {
        lemma_grew_refl(r);
        assert(r.steps.take(p.steps.len() as int) =~= p.steps);
    }
    assert forall|v: int| e.steps.len() <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Evicted implies exists|m: int| 0 <= m <= xs.len()
        && sents(r.steps.take(v)).len() == flights(h, b).len() + (#[trigger] flights(h, xs.take(m))).len() by {
        let m = if v >= p.steps.len() {
            k
        } else {
            assert(r.steps[v] == p.steps[v] && r.steps.take(v) =~= p.steps.take(v));
            assert(p.steps[v].act is Evicted);
            choose|m: int| 0 <= m <= k && (#[trigger] chain[m]).h3s.conn.v_phase_spec() is Open && sents(p.steps.take(v)) == sents(chain[m].h3s.conn.ld.steps)
        };
        assert(sents(r.steps.take(v)) == sents(chain[m].h3s.conn.ld.steps));
        let ys = sent_acts(n, q0, chain[m], m, gs);
        lemma_rec_chain(old, c, now, new, chain, paths, a, gs, m);
        lemma_told_len(new.hist, a + ys, chain[m].h3s.conn, old.slots[c].addrs, now);
        lemma_flights_cat(new.hist, a, ys);
        lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, m);
        lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
        lemma_log_prefix(new.hist, n, old.slots[c], now, paths, chain, k, m);
        assert(xs.take(m) =~= ys);
        lemma_len_free(new.hist, h, ys);
    }
}

proof fn lemma_log_prefix(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, m: int)
    requires
        0 <= m <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[m].h3s.conn.v_out_log().is_prefix_of(chain[k].h3s.conn.v_out_log()),
    decreases k - m,
{
    if m < k {
        lemma_log_prefix(h, n0, s0, now, paths, chain, k, m + 1);
        assert(sent_at(h, n0, s0, now, paths, chain, m));
        lemma_sent_transmit(chain[m], now, chain[m + 1], Some(paths[m]), ev_data(h[n0 + m]));
        let (a, b, c) = (chain[m].h3s.conn.v_out_log(), chain[m + 1].h3s.conn.v_out_log(), chain[k].h3s.conn.v_out_log());
        assert(a =~= c.take(a.len() as int)) by {
            assert forall|j: int| 0 <= j < a.len() implies a[j] == c[j] by {
                assert(b[j] == c.take(b.len() as int)[j]);
            }
        }
    }
}

/// An open connection's history has as many packets in flight as its life's acts.
proof fn lemma_told_len(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, addrs: Map<PathId, Addr>, t: u64)
    requires
        conn_rec(h, a, c, addrs, t),
        c.v_phase_spec() is Open,
    ensures
        sents(c.ld.steps).len() == flights(h, a).len(),
{
    reveal(conn_rec);
    reveal(tied);
    assert(a.take(a.len() as int) =~= a);
}

/// How many packets in flight acts sent does not depend on the history's records.
proof fn lemma_len_free(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>)
    ensures
        flights(h, a).len() == flights(h2, a).len(),
{
    lemma_flights_marks(h, a, a.len() as int);
    lemma_flights_marks(h2, a, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
}

} // verus!
