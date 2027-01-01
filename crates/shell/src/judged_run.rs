//! `judged` over a run: the acts of recovery woven into each life (`woven::whole`) agree with its connection's recovery at every view
//! the connection is open in, so each packet is decided once, after it was sent, and counted once (master clauses B7 and B8, in part).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::acked_run::{all_named, named};
#[cfg(verus_keep_ghost)]
use crate::gens::chain_acts;
#[cfg(verus_keep_ghost)]
use crate::recovered::{chain_of, chain_rec, Rec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{lemma_polls_none, lemma_polls_then, poll_act, polls_on};
#[cfg(verus_keep_ghost)]
use crate::home_full::{goes_on, lemma_on_woven, puts_all, steps_all};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdState;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::{last_dgram, lemma_rec_transmit};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
use crate::exact::*;
use crate::decided::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, lemma_sents_take, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::waiting;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents as sents_of};
use quic::api_spec::ld_run::{LdAct, LdRun, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, flying};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::spent;
use quic::datagram::{PathId, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The marks
// =====================================================================================================================

pub proof fn lemma_nth_in(s: Seq<LdStep>, tx: bool, i: int, c: nat)
    requires
        0 <= i <= s.len(),
    ensures
        i <= nth_mark(s, tx, i, c) <= s.len(),
        nth_mark(s, tx, i, c) <= nth_mark(s, tx, i, c + 1),
    decreases s.len() - i,
{
    if i < s.len() {
        if !marks(s[i].act, tx) {
            lemma_nth_in(s, tx, i + 1, c);
        } else if c == 0 {
            lemma_nth_in(s, tx, i + 1, 0);
        } else {
            lemma_nth_in(s, tx, i + 1, (c - 1) as nat);
        }
    }
}

pub proof fn lemma_nth_mono(s: Seq<LdStep>, tx: bool, i: int, c: nat, d: nat)
    requires
        0 <= i <= s.len(),
        c <= d,
    ensures
        i <= nth_mark(s, tx, i, c) <= nth_mark(s, tx, i, d) <= s.len(),
    decreases d,
{
    lemma_nth_in(s, tx, i, d);
    if c < d {
        lemma_nth_mono(s, tx, i, c, (d - 1) as nat);
        lemma_nth_in(s, tx, i, (d - 1) as nat);
    } else {
        lemma_nth_in(s, tx, i, c);
    }
}

/// Before the `c`th packet in flight is sent, `c` are.
proof fn lemma_nth_sents(s: Seq<LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
    ensures
        sents_of(s.take(nth_mark(s, true, i, c))).len() <= sents_of(s.take(i)).len() + c,
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_sents_take(s, i);
        if !marks(s[i].act, true) {
            lemma_nth_sents(s, i + 1, c);
        } else if c > 0 {
            lemma_nth_sents(s, i + 1, (c - 1) as nat);
        }
    }
}

// =====================================================================================================================
// What left in the acts
// =====================================================================================================================

pub proof fn lemma_flights_put(h: Seq<Ev>, a: Seq<Act>, x: Act)
    ensures
        flights(h, put(a, x)) == flights(h, a) + flights(h, seq![x]),
        flights(h, seq![x]).len() == marks_of(x, true),
        a.is_prefix_of(put(a, x)),
{
    let one = seq![x];
    assert(one.drop_last() =~= Seq::<Act>::empty() && one.last() == x);
    reveal_with_fuel(flights, 2);
    assert(flights(h, one.drop_last()) =~= Seq::<Flown>::empty());
    if is_rec(x) {
        assert(flights(h, a) + flights(h, one) =~= flights(h, a));
    } else {
        assert(put(a, x).drop_last() =~= a);
        assert(flights(h, put(a, x)) =~= flights(h, a) + flights(h, one));
    }
}

pub proof fn lemma_flights_cat(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    ensures
        flights(h, a + b) == flights(h, a) + flights(h, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flights(h, a) + flights(h, b) =~= flights(h, a));
    } else {
        lemma_flights_cat(h, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(flights(h, a + b) =~= flights(h, a) + flights(h, b));
    }
}

/// `n` acts of `xs` have as many packets in flight as marks.
pub proof fn lemma_flights_marks(h: Seq<Ev>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        flights(h, xs.take(n)).len() == marks_in(xs, true, n),
        flights(h, xs.take(n)).is_prefix_of(flights(h, xs)),
        n < xs.len() ==> flights(h, xs.take(n + 1)) == flights(h, xs.take(n)) + flights(h, seq![xs[n]]),
    decreases n,
{
    lemma_flights_cat(h, xs.take(n), xs.skip(n));
    assert(xs.take(n) + xs.skip(n) =~= xs);
    assert((flights(h, xs.take(n)) + flights(h, xs.skip(n))).take(flights(h, xs.take(n)).len() as int) =~= flights(h, xs.take(n)));
    if n < xs.len() {
        lemma_flights_cat(h, xs.take(n), seq![xs[n]]);
        assert(xs.take(n + 1) =~= xs.take(n) + seq![xs[n]]);
    }
    if n > 0 {
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, Seq::empty(), xs[n - 1]);
    } else {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    }
}

/// Stripped of recovery's acts, two lists sent the same.
pub proof fn lemma_flights_strip(h: Seq<Ev>, a: Seq<Act>)
    ensures
        flights(h, strip(a)) == flights(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_flights_strip(h, a.drop_last());
        let b = strip(a.drop_last());
        assert(b.push(blank(a.last())).drop_last() =~= b);
    } else {
        assert(strip(a) =~= a);
    }
}

// =====================================================================================================================
// Steps and acts, one after the other
// =====================================================================================================================

/// Steps `i` to `j`.
pub proof fn lemma_judged_range(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        sent_by(h, a, r, j, fs, m),
        all_judged(h, a),
        agrees(a, r, i),
    ensures
        all_judged(h, a + run_acts(r, addrs, i, j)),
        agrees(a + run_acts(r, addrs, i, j), r, j),
        flights(h, a + run_acts(r, addrs, i, j)) == flights(h, a),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        lemma_sents_grow(r.steps, j - 1, j);
        lemma_judged_range(h, a, r, addrs, i, j - 1, fs, m);
        let b = a + run_acts(r, addrs, i, j - 1);
        lemma_judged_step(h, b, r, j - 1, fs, m, addrs);
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        assert(a + run_acts(r, addrs, i, j) =~= b + ys);
        lemma_steps_rec(r, addrs, i, j);
        lemma_flights_rec(h, a, run_acts(r, addrs, i, j));
    }
}

/// Recovery's acts alone, all judged, decide nothing: nothing was sent.
proof fn lemma_none_decided(h: Seq<Ev>, ys: Seq<Act>)
    requires
        all_judged(h, ys),
        forall|x: int| 0 <= x < ys.len() ==> is_rec(#[trigger] ys[x]),
    ensures
        forall|k: PacketKind, pn: u64| !#[trigger] decided(ys, k, pn),
        forall|k: PacketKind, pn: u64| !#[trigger] is_counted(ys, k, pn),
{
    reveal(all_judged);
    assert forall|t: int| 0 <= t < ys.len() implies idle_act(#[trigger] ys[t]) by {
        lemma_undecided(h, ys, t);
    }
}

proof fn lemma_undecided(h: Seq<Ev>, ys: Seq<Act>, t: int)
    requires
        all_judged(h, ys),
        forall|x: int| 0 <= x < ys.len() ==> is_rec(#[trigger] ys[x]),
        0 <= t < ys.len(),
    ensures
        idle_act(ys[t]),
    decreases t,
{
    let a = ys.take(t);
    assert(judged(h, a, ys[t])) by {
        reveal(all_judged);
    }
    let e = Seq::<Act>::empty();
    assert forall|x: int| 0 <= x < a.len() implies is_rec(#[trigger] a[x]) && idle_act(a[x]) by {
        assert(a[x] == ys[x]);
        lemma_undecided(h, ys, x);
    }
    lemma_flights_rec(h, e, a);
    assert(e + a =~= a);
}

/// ... as `join` puts them.
pub proof fn lemma_judged_add(h: Seq<Ev>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        sent_by(h, a, r, j, fs, m),
        all_judged(h, a),
        agrees(a, r, i),
    ensures
        all_judged(h, join(a, run_acts(r, addrs, i, j))),
        agrees(join(a, run_acts(r, addrs, i, j)), r, j),
        flights(h, join(a, run_acts(r, addrs, i, j))) == flights(h, a),
{
    let ys = run_acts(r, addrs, i, j);
    lemma_judged_range(h, a, r, addrs, i, j, fs, m);
    if a.len() == 0 {
        assert(a + ys =~= ys);
        lemma_steps_rec(r, addrs, i, j);
        lemma_none_decided(h, ys);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(ys, k, pn) implies is_acked(a, k, pn) by {
            assert(decided(ys, k, pn));
        }
        lemma_agrees_as(ys, a, r, j);
    }
}

/// An act that is not recovery's.
pub proof fn lemma_judged_put(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        all_judged(h, a),
    ensures
        all_judged(h, put(a, x)),
        forall|r: LdRun, i: int| #[trigger] agrees(a, r, i) ==> agrees(put(a, x), r, i),
{
    if !is_rec(x) {
        let ys = seq![moved(a, x)];
        assert forall|n: int| 0 <= n < ys.len() implies idle_act(#[trigger] ys[n]) by {}
        lemma_idle_acts(h, a, ys);
        assert(put(a, x) =~= a + ys);
        assert forall|r: LdRun, i: int| #[trigger] agrees(a, r, i) implies agrees(put(a, x), r, i) by {
            lemma_agrees_as(a, put(a, x), r, i);
        }
    }
}

pub proof fn lemma_judged_put_all(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_judged(h, b),
    ensures
        all_judged(h, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_judged_put_all(h, b, xs.drop_last());
        lemma_judged_put(h, put_all(b, xs.drop_last()), xs.last());
    }
}

/// What a unit's steps and acts start from: `b` agrees with the history up to step `o`; with the acts `xs`, all that `r` sent left.
#[verifier::opaque]
pub open spec fn starts_at(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= o <= r.steps.len()
    &&& all_judged(h, b)
    &&& agrees(b, r, o)
    &&& tied(sents_of(r.steps), flights(h, b) + flights(h, xs), m)
    &&& sents_of(r.steps.take(o)).len() <= flights(h, b).len()
    &&& tx || flights(h, xs).len() == 0
}

/// How far the steps may go once `n` of the acts are in: no further than their packets.
pub proof fn lemma_far(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        0 <= n <= xs.len(),
    ensures
        o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        n > 0 ==> stop(r, tx, o, xs, n - 1) <= stop(r, tx, o, xs, n),
        sents_of(r.steps.take(stop(r, tx, o, xs, n))).len() <= flights(h, b).len() + flights(h, xs.take(n)).len(),
        sents_of(r.steps.take(r.steps.len() as int)).len() <= flights(h, b).len() + flights(h, xs).len(),
{
    reveal(starts_at);
    reveal(tied);
    let (s, l) = (r.steps, r.steps.len() as int);
    let c = marks_in(xs, tx, n);
    assert(s.take(l) =~= s);
    lemma_nth_mono(s, tx, o, 0, c);
    if n > 0 {
        lemma_nth_mono(s, tx, o, marks_in(xs, tx, n - 1), c);
    }
    lemma_flights_marks(h, xs, n);
    if tx {
        lemma_nth_sents(s, o, c);
    } else {
        lemma_sents_grow(s, stop(r, tx, o, xs, n), l);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_judged_weave(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        0 <= n <= xs.len(),
    ensures
        ({
            let a = weave(r, addrs, tx, o, b, xs, n);
            all_judged(h, a) && agrees(a, r, stop(r, tx, o, xs, n)) && flights(h, a) == flights(h, b) + flights(h, xs.take(n))
        }),
    decreases n,
{
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_flights_marks(h, xs, n);
    let left = flights(h, b) + flights(h, xs.take(n));
    assert(left.is_prefix_of(fs)) by {
        assert(fs.take(left.len() as int) =~= flights(h, b) + flights(h, xs).take(flights(h, xs.take(n)).len() as int));
    }
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(left =~= flights(h, b));
        reveal(starts_at);
        lemma_judged_add(h, b, r, addrs, o, j, fs, m);
    } else {
        lemma_judged_weave(h, r, addrs, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        let (a, x) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
        lemma_judged_put(h, a, x);
        lemma_flights_put(h, a, x);
        assert(flights(h, put(a, x)) =~= left);
        let i = stop(r, tx, o, xs, n - 1);
        assert(agrees(put(a, x), r, i));
        assert(ld_ok(r) && tied(sents_of(r.steps), fs, m)) by {
            reveal(starts_at);
        }
        lemma_judged_add(h, put(a, x), r, addrs, i, j, fs, m);
    }
}

pub proof fn lemma_judged_woven(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
    ensures
        all_judged(h, woven(r, addrs, tx, o, b, xs)),
        agrees(woven(r, addrs, tx, o, b, xs), r, r.steps.len() as int),
{
    let n = xs.len() as int;
    lemma_judged_weave(h, r, addrs, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    let a = weave(r, addrs, tx, o, b, xs, n);
    let fs = flights(h, a);
    assert(fs.take(fs.len() as int) =~= fs);
    assert(ld_ok(r) && tied(sents_of(r.steps), fs, m)) by {
        reveal(starts_at);
    }
    lemma_judged_add(h, a, r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int, fs, m);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The whole lives `fs` of the lives `w` at the view `s`: what they decided they decided once, and a life whose connection is open
/// agrees with its recovery.
#[verifier::opaque]
pub open spec fn judged_at(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& forall|j: int| 0 <= j < fs.len() ==> all_judged(h, #[trigger] fs[j])
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> agrees(
        fs[w.who[c]],
        s.slots[c].q.h3s.conn.ld,
        s.slots[c].q.h3s.conn.ld.steps.len() as int,
    )
}

#[verifier::opaque]
pub open spec fn unit_chained(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    (u matches Unit::Transmit { slot, now }) && w.who.contains_key(u->Transmit_slot) ==> w2.ls[w.who[u->Transmit_slot]].acts
        == w.ls[w.who[u->Transmit_slot]].acts + crate::gens::chain_acts(old, u->Transmit_slot, u->Transmit_now, new)
}

/// What the run says of one unit and the lives before and after it.
#[verifier::opaque]
pub open spec fn unit_at(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_ok(old, u, new)
    &&& unit_turn(old, u)
    &&& old.hist.is_prefix_of(new.hist)
    &&& new.hist.is_prefix_of(h)
    &&& world_ok(old, w)
    &&& world_ok(new, w2)
    &&& recs_told(old, w)
    &&& recs_told(new, w2)
    &&& grows(w.ls, w2.ls)
    &&& sends_new(old, new, w, w2)
    &&& u is Transmit || logs_same(old, new)
    &&& who_kept(w, w2)
    &&& w.owner.submap_of(w2.owner)
    &&& roads_known(old, w) && roads_known(new, w2)
    &&& crate::slot_paths::slots_on_paths(old)
    &&& unit_chained(old, u, new, w, w2)
}

/// A history that has grown starts where it was.
pub proof fn lemma_agrees_grew(a: Seq<Act>, o: LdRun, r: LdRun)
    requires
        agrees(a, o, o.steps.len() as int),
        r.grew(o),
    ensures
        agrees(a, r, o.steps.len() as int),
        sents_of(r.steps.take(o.steps.len() as int)) == sents_of(o.steps),
        o.steps.len() <= r.steps.len(),
{
    reveal(LdRun::grew);
    reveal(agrees);
    let n = o.steps.len() as int;
    assert(r.steps.take(n) =~= o.steps);
    assert(o.steps.take(n) =~= o.steps);
    assert(r.at(n) == o.at(n));
    crate::decided::lemma_stepped_as(o, r, n);
    assert forall|k: PacketKind, pn: u64| spent(o, n, k, pn) implies #[trigger] spent(r, n, k, pn) by {}
    assert(all_there(a, r, n)) by {
        assert forall|k: PacketKind, pn: u64| sent_in(r, n, k, pn) implies #[trigger] sent_in(o, n, k, pn) by {
            assert(r.steps.take(n) == o.steps.take(n));
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] sent_in(r, n, k, pn) && r.at(n).v.space_gen[sp(k)] == 0 implies decided(a, k, pn) || holds(
            r.at(n).fl[sp(k)],
            pn,
        ) by {
            assert(sent_in(o, n, k, pn));
        }
    }
}

/// Before the first step.
proof fn lemma_agrees_new(r: LdRun)
    ensures
        agrees(Seq::empty(), r, 0),
        sents_of(r.steps.take(0)).len() == 0,
{
    reveal(agrees);
    reveal_with_fuel(sents_of, 1);
}

/// All that an open connection sent in flight is what its life did, read off the last history.
pub proof fn lemma_told_last(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        recs_told(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ld_ok(s.slots[c].q.h3s.conn.ld),
        tied(sents_of(s.slots[c].q.h3s.conn.ld.steps), flights(h, w.ls[w.who[c]].acts), s.slots[c].addrs),
        sents_of(s.slots[c].q.h3s.conn.ld.steps).len() == flights(h, w.ls[w.who[c]].acts).len(),
{
    let (j, r, m) = (w.who[c], s.slots[c].q.h3s.conn.ld, s.slots[c].addrs);
    let a = w.ls[j].acts;
    assert(s.slots.dom().contains(c));
    lemma_upto_now(s, w, c);
    lemma_life_refl(w.ls[j]);
    lemma_upto_on(s, w, j, h, w.ls[j], r, m, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    reveal(rec_upto);
    reveal(tied);
}

pub proof fn lemma_unit_grew(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
    ensures
        j < w.ls.len() ==> w.ls[j].acts.is_prefix_of(w2.ls[j].acts),
        u is Transmit || unsent(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, w2.ls[j].acts),
{
    reveal(unit_at);
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    if !(u is Transmit) {
        lemma_unsent(old, new, w, w2, j);
    }
}

/// The acts of life `j` are those it had, then the unit's; none of them sent unless the unit is a transmit.
pub proof fn lemma_unit_acts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
    ensures
        ({
            let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
            let xs = w2.ls[j].acts.skip(a.len() as int);
            &&& w2.ls[j].acts == a + xs
            &&& flights(h, w2.ls[j].acts) == flights(h, a) + flights(h, xs)
            &&& u is Transmit || flights(h, xs).len() == 0
        }),
{
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    let l2 = w2.ls[j].acts;
    let xs = l2.skip(a.len() as int);
    lemma_unit_grew(h, old, u, new, w, w2, j);
    assert(l2 =~= a + xs);
    lemma_flights_cat(h, a, xs);
    if !(u is Transmit) {
        lemma_no_flights(h, l2, a.len() as int, xs);
    }
}

/// The recovery that an open connection had before the unit, and its life's packets then.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_before(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let o = old.slots[c].q.h3s.conn;
            &&& old.slots.contains_key(c)
            &&& w.who[c] == w2.who[c] && 0 <= w.who[c] < w.ls.len()
            &&& o.v_phase_spec() is Open
            &&& new.slots[c].q.h3s.conn.ld.grew(o.ld)
            &&& sents_of(o.ld.steps).len() == flights(h, w.ls[w.who[c]].acts).len()
        }),
{
    reveal(unit_at);
    assert(new.slots.dom().contains(c));
    assert(old.slots.dom().contains(c));
    lemma_ld_on(old, u, new, c, w.ls[w.who[c]].acts);
    lemma_told_last(h, old, w, c);
}

/// The life that slot `c` leads after a unit, its connection open.
#[verifier::spinoff_prover]
pub proof fn lemma_open_starts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            starts_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, o, b, w2.ls[j].acts.skip(n), new.slots[c].addrs)
        }),
{
    let (j, r, m) = (w2.who[c], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    assert(ld_ok(r) && tied(sents_of(r.steps), flights(h, w2.ls[j].acts), m) && 0 <= j < w2.ls.len() && (w.who.contains_key(c) || j >= w.ls.len()
        && !old.slots.contains_key(c))) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        lemma_told_last(h, new, w2, c);
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    lemma_unit_acts(h, old, u, new, w, w2, j);
    if w.who.contains_key(c) {
        lemma_unit_before(h, old, u, new, w, w2, c);
        let o = old.slots[c].q.h3s.conn.ld;
        lemma_whole_flights(h, w.ls, fs, j);
        assert(all_judged(h, fs[j]) && agrees(fs[j], o, o.steps.len() as int)) by {
            assert(fs.len() == w.ls.len()) by {
                reveal(wholes);
            }
            reveal(judged_at);
        }
        lemma_agrees_grew(fs[j], o, r);
        reveal(starts_at);
    } else {
        lemma_agrees_new(r);
        assert(all_judged(h, Seq::empty())) by {
            reveal(all_judged);
        }
        reveal(starts_at);
    }
}

/// A CONNECTION_CLOSE alone, unpadded, is in no flight (RFC 9002 §2).
proof fn lemma_close_flies(ps: Seq<SpecOutPacket>)
    requires
        all_close(ps),
    ensures
        flying(ps).len() == 0,
    decreases ps.len(),
{
    reveal_with_fuel(flying, 1);
    if ps.len() > 0 {
        let p = ps.last();
        assert(p == ps[ps.len() - 1]);
        assert forall|j: int| 0 <= j < p.frames.len() implies #[trigger] p.frames[j] is ConnectionClose by {
            assert(ps[ps.len() - 1].frames[j] is ConnectionClose);
        }
        assert(p.padding == 0);
        assert(!quic::api_spec::ld_sent::in_flight(p)) by {
            reveal(quic::api_spec::ld_sent::elic);
        }
        let zs = ps.drop_last();
        assert(all_close(zs)) by {
            assert forall|i: int, j: int| 0 <= i < zs.len() && 0 <= j < zs[i].frames.len() implies #[trigger] zs[i].frames[j] is ConnectionClose by {
                assert(zs[i] == ps[i]);
            }
            assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]).padding == 0 by {
                assert(zs[i] == ps[i]);
            }
        }
        lemma_close_flies(zs);
    }
}

pub proof fn lemma_closes_flights(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        closes_from(a, n),
        0 <= n <= a.len(),
    ensures
        flights(h, a) == flights(h, a.take(n)),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let z = a.drop_last();
        assert(closes_from(z, n)) by {
            reveal(closes_from);
            assert forall|i: int| n <= i < z.len() implies (#[trigger] z[i] matches Act::Sent { ps, .. } ==> all_close(ps)) by {
                assert(z[i] == a[i]);
            }
        }
        lemma_closes_flights(h, z, n);
        assert(z.take(n) =~= a.take(n));
        assert(a.last() == a[a.len() - 1]);
        if a.last() is Sent {
            let (at, ps) = (a.last()->Sent_at, a.last()->Sent_ps);
            assert(all_close(ps)) by {
                reveal(closes_from);
            }
            lemma_close_flies(ps);
            assert(flown(h[at], ps) =~= Seq::<Flown>::empty());
        }
        assert(flights(h, a) =~= flights(h, z));
    }
}

/// The history of a transmit's last open call goes on from the connection's.
#[verifier::spinoff_prover]
proof fn lemma_chain_end(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, x: Rec, m: int, y: Rec,
    i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        rec_at(old.slots[c].q.h3s.conn, now),
        x.r == old.slots[c].q.h3s.conn.ld,
        x.addrs == old.slots[c].addrs,
        y.r == x.r,
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain_rec(chain, old.slots[c].addrs, m, x, i).r == chain_rec(chain, old.slots[c].addrs, 0, y, i).r,
        chain_rec(chain, old.slots[c].addrs, 0, y, i).r.grew(old.slots[c].q.h3s.conn.ld),
        chain_rec(chain, old.slots[c].addrs, m, x, i).addrs == old.slots[c].addrs,
        chain[i].h3s.conn.v_phase_spec() is Open ==> rec_at(chain[i].h3s.conn, now) && chain[i].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld)
            && polls_on(chain[i].h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        polls_on(chain_rec(chain, old.slots[c].addrs, 0, y, i).r, old.slots[c].q.h3s.conn.ld.steps.len() as int),
    decreases i,
{
    if i <= 0 {
        assert(chain[0] == old.slots[c].q);
        lemma_polls_none(old.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
        assert(old.slots[c].q.h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld)) by {
            let o = old.slots[c].q.h3s.conn.ld;
            reveal(LdRun::grew);
            assert(o.steps.take(o.steps.len() as int) =~= o.steps);
        }
    } else {
        let k = i - 1;
        lemma_chain_end(old, c, now, new, chain, paths, x, m, y, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        let (p, q) = (chain[k], chain[i]);
        lemma_rec_transmit(p, now, q, Some(paths[k]), ev_data(new.hist[old.hist.len() + k]));
        if q.h3s.conn.v_phase_spec() is Open || !quic::conn::only_close(last_dgram(q)) {
            quic::api_spec::ld_run::lemma_grew_trans(old.slots[c].q.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld);
            let d = ev_data(new.hist[old.hist.len() + k]);
            quictls::qsg::polls::lemma_polls_transmit(p, now, q, Some(paths[k]), d);
            quictls::qsg::polls::lemma_anew_transmit(p, now, q, Some(paths[k]), d);
            lemma_polls_then(old.slots[c].q.h3s.conn.ld, p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.v_peer_mad_spec(), false);
        }
    }
}

/// The history of a transmit's last open call is one of the life's packets by the unit's end, and goes on from the connection's.
#[verifier::spinoff_prover]
proof fn lemma_end_history(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>) -> (n: int)
    requires
        sent_ok(old, c, now, new),
        now == old.last_now,
        old.hist.is_prefix_of(new.hist),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        conn_rec(old.hist, a, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        crate::recs::acts_in(old.hist, a),
    ensures
        rec_told(new.hist, a + chain_acts(old, c, now, new), end_ld(old, now, new, c), old.slots[c].addrs, n),
        end_ld(old, now, new, c).grew(old.slots[c].q.h3s.conn.ld),
        polls_on(end_ld(old, now, new, c), old.slots[c].q.h3s.conn.ld.steps.len() as int),
        new.slots[c].addrs == old.slots[c].addrs,
{
    let q0 = old.slots[c].q;
    let (o, m) = (q0.h3s.conn.ld, old.slots[c].addrs);
    assert(rec_at(q0.h3s.conn, now) && rec_told(old.hist, a, o, m, a.len() as int)) by {
        reveal(conn_rec);
    }
    let (chain, paths) = crate::gens::lemma_chain_is(old, c, now, new);
    let k = new.hist.len() - old.hist.len();
    let x = Rec { r: o, addrs: m, n: a.len() as int };
    assert(a.take(a.len() as int) =~= a);
    crate::recs::lemma_told_on(old.hist, new.hist, a, a, o, m, a.len() as int);
    assert(conn_rec(new.hist, a, q0.h3s.conn, m, now)) by {
        reveal(conn_rec);
    }
    let gs = crate::sealed::unit_gens(old, c, now, new);
    crate::recovered::lemma_chain_rec(old, c, now, new, chain, paths, a, x, gs, k);
    let y = chain_rec(chain, m, a.len() as int, x, k);
    let x0 = Rec { r: o, addrs: m, n: 0 };
    lemma_chain_end(old, c, now, new, chain, paths, x, a.len() as int, x0, k);
    assert(end_ld(old, now, new, c) == y.r);
    // the last call sends nothing
    let (p, q) = (chain[k], chain[k + 1]);
    assert(q == new.slots[c].q);
    if q != p {
        lemma_sent_transmit(p, now, q, None, Seq::empty());
        assert(sent_acts(old.hist.len() as int, q0, p, k, gs) =~= chain_acts(old, c, now, new)) by {
            assert(p.h3s.conn.v_out_log() == q.h3s.conn.v_out_log());
        }
    }
    y.n
}

/// The packets of a unit's life are where the history at its end has them, and what closes after the first `n` sends none that counts.
#[verifier::spinoff_prover]
proof fn lemma_end_flights(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, l2: Seq<Act>, n: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        w2.ls[j].acts == l2,
        0 <= n <= l2.len(),
        closes_from(l2, n),
    ensures
        flights(h, l2) == flights(h, l2.take(n)),
        flights(h, l2.take(n)) == flights(new.hist, l2.take(n)),
{
    lemma_closes_flights(h, l2, n);
    reveal(unit_at);
    let t = l2.take(n);
    crate::recs::lemma_owned_in(new, w2, j);
    assert(crate::recs::acts_in(new.hist, t)) by {
        assert forall|i: int, at: int| 0 <= i < t.len() && #[trigger] takes(t[i], at) implies 0 <= at < new.hist.len() by {
            assert(t[i] == l2[i]);
        }
    }
    assert(t.take(t.len() as int) =~= t);
    crate::recs::lemma_flights_on(new.hist, h, t, t);
}

/// What the ended life's history is told of: the one it had, then the transmit's acts (split from `lemma_end_starts` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_end_told(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> (n: int)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        u matches Unit::Transmit { slot, .. } && slot == c,
        ending_unit(old, new, c),
        w2.who.contains_key(c),
        w.who.contains_key(c),
        w2.who[c] == w.who[c],
    ensures
        ({
            let j = w.who[c];
            let l2 = w.ls[j].acts + chain_acts(old, c, u->Transmit_now, new);
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& w2.ls[j].acts == l2
            &&& rec_told(new.hist, l2, end_ld(old, u->Transmit_now, new, c), old.slots[c].addrs, n)
            &&& sent_ok(old, c, u->Transmit_now, new)
            &&& end_ld(old, u->Transmit_now, new, c).grew(old.slots[c].q.h3s.conn.ld)
        }),
{
    reveal(unit_at);
    let (j, now) = (w.who[c], u->Transmit_now);
    assert(old.slots.dom().contains(c));
    let q0 = old.slots[c].q;
    let (m, a) = (old.slots[c].addrs, w.ls[j].acts);
    assert(sent_ok(old, c, now, new));
    assert(now == old.last_now);
    assert(conn_rec(old.hist, a, q0.h3s.conn, m, old.last_now));
    crate::recs::lemma_owned_in(old, w, j);
    let n = lemma_end_history(old, c, now, new, a);
    let l2 = a + chain_acts(old, c, now, new);
    assert(w2.ls[j].acts == l2) by {
        reveal(unit_chained);
    }
    n
}

/// The life that a transmit ended: the history of its last open call is one of its packets, and goes on from the one it had.
#[verifier::spinoff_prover]
pub proof fn lemma_end_starts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        u matches Unit::Transmit { slot, .. } && slot == c,
        ending_unit(old, new, c),
        w2.who.contains_key(c),
        w.who.contains_key(c),
        w2.who[c] == w.who[c],
    ensures
        ({
            let j = w.who[c];
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            &&& 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& starts_at(h, end_ld(old, u->Transmit_now, new, c), true, o, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int), new.slots[c].addrs)
            &&& end_ld(old, u->Transmit_now, new, c).grew(old.slots[c].q.h3s.conn.ld)
        }),
{
    reveal(unit_at);
    let (j, now) = (w.who[c], u->Transmit_now);
    assert(old.slots.dom().contains(c));
    let q0 = old.slots[c].q;
    let (o, m, a) = (q0.h3s.conn.ld, old.slots[c].addrs, w.ls[j].acts);
    let n = lemma_end_told(h, old, u, new, w, w2, fs, c);
    crate::recs::lemma_owned_in(old, w, j);
    let r = end_ld(old, now, new, c);
    let xs = chain_acts(old, c, now, new);
    let l2 = a + xs;
    lemma_unit_acts(h, old, u, new, w, w2, j);
    assert(l2.skip(a.len() as int) =~= xs);
    lemma_end_flights(h, old, u, new, w, w2, j, l2, n);
    assert(all_judged(h, fs[j]) && agrees(fs[j], o, o.steps.len() as int)) by {
        assert(fs.len() == w.ls.len()) by {
            reveal(wholes);
        }
        reveal(judged_at);
    }
    lemma_agrees_grew(fs[j], o, r);
    lemma_whole_flights(h, w.ls, fs, j);
    assert(sents_of(o.steps).len() == flights(h, a).len()) by {
        lemma_told_last(h, old, w, c);
    }
    reveal(starts_at);
}

/// What recovery's polls add to a life: a packet given up for room, and of a batch of losses, a packet counted and congestion seen.
pub open spec fn poll_added(y: Act) -> bool {
    y is Lost || y is Counted || y is Persist
}

proof fn lemma_persist_added(v: SpecRecovery, b: SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|i: int| 0 <= i < persist_acts(v, b, addrs, n).len() ==> poll_added(#[trigger] persist_acts(v, b, addrs, n)[i]),
    decreases n,
{
    if n > 0 {
        lemma_persist_added(v, b, addrs, n - 1);
        let ys = persist_acts(v, b, addrs, n - 1);
        let zs = persist_acts(v, b, addrs, n);
        assert forall|i: int| 0 <= i < zs.len() implies poll_added(#[trigger] zs[i]) by {
            if i < ys.len() {
                assert(zs[i] == ys[i]);
            }
        }
    }
}

proof fn lemma_step_added(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        poll_act(act),
    ensures
        forall|i: int| 0 <= i < step_acts(a, act, b, addrs).len() ==> poll_added(#[trigger] step_acts(a, act, b, addrs)[i]),
{
    if act is Pump {
        if a.v.backlog.len() > 0 {
            lemma_persist_added(b.v, a.v.backlog[0], addrs, a.v.backlog[0].next + 1int);
        }
    }
}

/// Acts that a transmit puts after `b`, woven with its polls: its own, and what polls add.
pub proof fn lemma_polls_woven(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, q: spec_fn(Act) -> bool)
    requires
        0 <= o <= r.steps.len(),
        polls_on(r, o),
        puts_all(xs, q),
        forall|y: Act| #[trigger] poll_added(y) ==> q(y),
    ensures
        goes_on(b, woven(r, addrs, true, o, b, xs), q),
{
    assert(steps_all(r, addrs, o, q)) by {
        reveal(steps_all);
        reveal(polls_on);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            assert(poll_act(r.steps[v].act));
            lemma_step_added(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(poll_added(ys[i]));
        }
    }
    lemma_on_woven(r, addrs, true, o, b, xs, q);
}

/// The unit is the transmit that ended the connection of life `j`.
pub open spec fn ends_here(old: SpecServer, u: Unit, new: SpecServer, w2: World, j: int) -> bool {
    &&& led(w2, j)
    &&& u matches Unit::Transmit { slot, .. } && slot == leader(w2, j)
    &&& ending_unit(old, new, leader(w2, j))
}

/// Of such a life: it was there, and after the unit it is woven by the history of the last open call, which goes on from the connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_ends_shape(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        ends_here(old, u, new, w2, j),
    ensures
        ({
            let c = leader(w2, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let r = end_ld(old, u->Transmit_now, new, c);
            &&& j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j
            &&& old.slots.contains_key(c) && u->Transmit_slot == c
            &&& r.grew(old.slots[c].q.h3s.conn.ld)
            &&& polls_on(r, o)
            &&& quic::api_spec::ld_run::ld_ok(r)
            &&& unfired(r, o)
            &&& 0 <= o <= r.steps.len()
            &&& whole_next(old, u, new, w, w2, fs)[j] == woven(r, new.slots[c].addrs, true, o, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    let c = leader(w2, j);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    reveal(unit_at);
    assert(old.slots.dom().contains(c));
    assert(w.who.contains_key(c) && w.who[c] == j) by {
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    let (q0, now) = (old.slots[c].q, u->Transmit_now);
    let a = w.ls[j].acts;
    assert(sent_ok(old, c, now, new));
    assert(now == old.last_now);
    assert(conn_rec(old.hist, a, q0.h3s.conn, old.slots[c].addrs, old.last_now));
    crate::recs::lemma_owned_in(old, w, j);
    let n = lemma_end_history(old, c, now, new, a);
    let r = end_ld(old, now, new, c);
    let o = q0.h3s.conn.ld;
    assert(o.steps.len() <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(unfired(r, o.steps.len() as int)) by {
        reveal(polls_on);
        reveal(unfired);
    }
    reveal(whole_next);
}

/// Of any other life with no open connection after the unit: what it did is put to what it was.
#[verifier::spinoff_prover]
pub proof fn lemma_put_shape(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        0 <= j < w2.ls.len(),
        !(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open),
        !ends_here(old, u, new, w2, j),
        !crate::ending_heard::cuts_here(old, u, new, w2, j),
    ensures
        whole_next(old, u, new, w, w2, fs)[j] == put_all(
            if j < w.ls.len() { fs[j] } else { Seq::empty() },
            w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
        ),
{
    hide(put_all);
    reveal(whole_next);
}

proof fn lemma_life_refl(l: Life)
    ensures
        life_grows(l, l),
{
    let ls = seq![l];
    lemma_grows_refl(ls);
    assert(life_grows(ls[0], ls[0]));
}

pub proof fn lemma_whole_flights(h: Seq<Ev>, ls: Seq<Life>, fs: Seq<Seq<Act>>, j: int)
    requires
        wholes(ls, fs),
        0 <= j < ls.len(),
    ensures
        flights(h, fs[j]) == flights(h, ls[j].acts),
{
    reveal(wholes);
    assert(strip(fs[j]) == strip(ls[j].acts));
    lemma_flights_strip(h, fs[j]);
    lemma_flights_strip(h, ls[j].acts);
}

proof fn lemma_no_flights(h: Seq<Ev>, l2: Seq<Act>, n: int, xs: Seq<Act>)
    requires
        0 <= n && n + xs.len() <= l2.len(),
        forall|i: int| n <= i < l2.len() ==> !(#[trigger] l2[i] is Sent),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] == l2[n + i],
    ensures
        flights(h, xs).len() == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(xs.last() == l2[n + xs.len() - 1]);
        lemma_no_flights(h, l2, n, xs.drop_last());
    }
}

/// One unit.
proof fn lemma_unit_judged(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
    ensures
        judged_at(h, new, w2, whole_next(old, u, new, w, w2, fs)),
{
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(gs.len() == w2.ls.len() && fs.len() == w.ls.len()) by {
        reveal(whole_next);
        reveal(wholes);
    }
    assert forall|j: int| 0 <= j < gs.len() implies all_judged(h, #[trigger] gs[j]) by {
        lemma_life_judged(h, old, u, new, w, w2, fs, j);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies agrees(
        gs[w2.who[c]],
        new.slots[c].q.h3s.conn.ld,
        new.slots[c].q.h3s.conn.ld.steps.len() as int,
    ) by {
        let j = w2.who[c];
        lemma_leads(old, u, new, w, w2, h, c);
        lemma_life_judged(h, old, u, new, w, w2, fs, j);
    }
    reveal(judged_at);
}

/// The slot that leads a life is the one.
pub proof fn lemma_leads(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, h: Seq<Ev>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
    ensures
        led(w2, w2.who[c]),
        leader(w2, w2.who[c]) == c,
        0 <= w2.who[c] < w2.ls.len(),
{
    reveal(unit_at);
    assert(new.slots.dom().contains(c));
}

#[verifier::spinoff_prover]
proof fn lemma_life_judged(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        fs.len() == w.ls.len(),
        0 <= j < w2.ls.len(),
    ensures
        ({
            let g = whole_next(old, u, new, w, w2, fs)[j];
            &&& all_judged(h, g)
            &&& led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open ==> agrees(
                g,
                new.slots[leader(w2, j)].q.h3s.conn.ld,
                new.slots[leader(w2, j)].q.h3s.conn.ld.steps.len() as int,
            )
        }),
{
    reveal(whole_next);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    assert(all_judged(h, b)) by {
        reveal(judged_at);
        reveal(all_judged);
    }
    lemma_judged_put_all(h, b, xs);
    if led(w2, j) {
        let c = leader(w2, j);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
        let q = new.slots[c].q.h3s.conn;
        if u matches Unit::Transmit { slot, now } && slot == c && ending_unit(old, new, c) {
            reveal(unit_at);
            assert(old.slots.dom().contains(c));
            assert(w.who.contains_key(c) && w.who[c] == j) by {
                if !w.who.contains_key(c) {
                    assert(!old.slots.dom().contains(c));
                }
            }
            lemma_end_starts(h, old, u, new, w, w2, fs, c);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            lemma_judged_woven(h, end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, true, o, b, xs, new.slots[c].addrs);
        }
        if crate::ending_heard::cuts_here(old, u, new, w2, j) {
            crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            lemma_judged_woven(h, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, o, b, xs, new.slots[c].addrs);
        }
        if q.v_phase_spec() is Open {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            lemma_open_starts(h, old, u, new, w, w2, fs, c);
            lemma_judged_woven(h, q.ld, new.slots[c].addrs, u is Transmit, o, b, xs, new.slots[c].addrs);
            let a = woven(q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            lemma_pathed_judged(h, new.hist, a, b.len() as int, road(old, c), road(new, c));
            crate::woven::lemma_strayed_judged(h, old, u, new, c, pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)));
        }
    }
}

/// The whole lives at view `k`.
pub proof fn lemma_judged_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        judged_at(h, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(judged_at);
    } else {
        let i = k - 1;
        lemma_judged_upto(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_unit_judged(h, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
    }
}

/// A packet of one datagram that left in flight is among those it was sent with (split from `lemma_flew_pkt`: 8.6M on one of five seeds).
#[verifier::spinoff_prover]
proof fn lemma_flew_in(e: Ev, ps: Seq<SpecOutPacket>, j: int) -> (i: int)
    requires
        0 <= j < flown(e, ps).len(),
        elic(flown(e, ps)[j].p),
    ensures
        0 <= i < ps.len(),
        ps[i] == flown(e, ps)[j].p,
        pkt_of(ev_now(e), ev_peer(e), ps[i]).counts,
{
    lemma_flying_in(ps, j)
}

/// A packet that left in flight is among the packets sent, and with rising numbers it is the one that `find_pkt` finds.
#[verifier::spinoff_prover]
proof fn lemma_flew_pkt(h: Seq<Ev>, a: Seq<Act>, m: int) -> (n: int)
    requires
        0 <= m < flights(h, a).len(),
        elic(flights(h, a)[m].p),
    ensures
        0 <= n < pkts(h, a).len(),
        pkts(h, a)[n].k == flights(h, a)[m].p.kind,
        pkts(h, a)[n].pn == flights(h, a)[m].p.pn,
        pkts(h, a)[n].counts,
    decreases a.len(),
{
    let b = a.drop_last();
    let (f, x) = (flights(h, b), pkts(h, b));
    if m < f.len() {
        assert(flights(h, a)[m] == f[m]);
        let n = lemma_flew_pkt(h, b, m);
        assert(pkts(h, a)[n] == x[n]);
        n
    } else {
        let (e, ps) = (h[a.last()->Sent_at], a.last()->Sent_ps);
        assert(flights(h, a) == f + flown(e, ps));
        let i = lemma_flew_in(e, ps, m - f.len());
        let y = ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(e), ev_peer(e), p));
        assert(pkts(h, a) == x + y);
        assert(y[i] == pkt_of(ev_now(e), ev_peer(e), ps[i]));
        assert((x + y)[x.len() + i] == y[i]);
        x.len() + i
    }
}

proof fn lemma_flying_in(ps: Seq<SpecOutPacket>, m: int) -> (i: int)
    requires
        0 <= m < flying(ps).len(),
    ensures
        0 <= i < ps.len(),
        ps[i] == flying(ps)[m],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if m < flying(d).len() {
        lemma_flying_in(d, m)
    } else {
        ps.len() - 1
    }
}

proof fn lemma_find_at(xs: Seq<Pkt>, n: int)
    requires
        0 <= n < xs.len(),
        forall|i: int, j: int| 0 <= i < j < xs.len() && (#[trigger] xs[i]).k == (#[trigger] xs[j]).k ==> xs[i].pn < xs[j].pn,
    ensures
        find_pkt(xs, xs[n].k, xs[n].pn) == Some(xs[n]),
    decreases xs.len(),
{
    if n < xs.len() - 1 {
        let d = xs.drop_last();
        assert(xs[n].k == xs[xs.len() - 1].k ==> xs[n].pn < xs[xs.len() - 1].pn);
        assert forall|i: int, j: int| 0 <= i < j < d.len() && (#[trigger] d[i]).k == (#[trigger] d[j]).k implies d[i].pn < d[j].pn by {
            assert(d[i] == xs[i] && d[j] == xs[j]);
        }
        lemma_find_at(d, n);
        assert(d[n] == xs[n]);
    }
}

pub proof fn lemma_pkts_cat(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    ensures
        pkts(h, a).is_prefix_of(pkts(h, a + b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(pkts(h, a).take(pkts(h, a).len() as int) =~= pkts(h, a));
    } else {
        lemma_pkts_cat(h, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(pkts(h, a + b).take(pkts(h, a).len() as int) =~= pkts(h, a + b.drop_last()).take(pkts(h, a).len() as int));
    }
}

/// Rising numbers in all the acts are rising in the first of them, and `find_pkt` finds what flew.
#[verifier::spinoff_prover]
proof fn lemma_flew_found(h: Seq<Ev>, l: Life, i: int, k: PacketKind, pn: u64)
    requires
        numbers_rise(h, l),
        0 <= i <= l.acts.len(),
        flew(h, l.acts.take(i), k, pn),
    ensures
        find_pkt(pkts(h, l.acts.take(i)), k, pn) matches Some(y) && y.counts,
{
    hide(pkts);
    let a = l.acts.take(i);
    let m = choose|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).p.kind == k && flights(h, a)[m].p.pn == pn && elic(flights(h, a)[m].p);
    let n = lemma_flew_pkt(h, a, m);
    lemma_pkts_cat(h, a, l.acts.skip(i));
    assert(a + l.acts.skip(i) =~= l.acts);
    lemma_find_in_prefix(pkts(h, a), pkts(h, l.acts), n);
}

/// `lemma_find_at` in a prefix of a list with rising numbers.
proof fn lemma_find_in_prefix(xs: Seq<Pkt>, ys: Seq<Pkt>, n: int)
    requires
        0 <= n < xs.len(),
        xs.is_prefix_of(ys),
        forall|i: int, j: int| 0 <= i < j < ys.len() && (#[trigger] ys[i]).k == (#[trigger] ys[j]).k ==> ys[i].pn < ys[j].pn,
    ensures
        find_pkt(xs, xs[n].k, xs[n].pn) == Some(xs[n]),
{
    assert forall|i: int, j: int| 0 <= i < j < xs.len() && (#[trigger] xs[i]).k == (#[trigger] xs[j]).k implies xs[i].pn < xs[j].pn by {
        assert(xs[i] == ys[i] && xs[j] == ys[j]);
    }
    lemma_find_at(xs, n);
}

/// `all_judged` in the words of the master theorem.
proof fn lemma_decided_is(h: Seq<Ev>, l: Life)
    requires
        all_judged(h, l.acts),
        all_named(h, l.acts),
        numbers_rise(h, l),
    ensures
        decided_once(h, l),
{
    hide(numbers_rise);
    assert forall|i: int| 0 <= i < l.acts.len() implies decides_new(h, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(judged(h, l.acts.take(i), l.acts[i])) by {
            reveal(all_judged);
        }
        assert(named(h, l.acts.take(i), l.acts[i])) by {
            reveal(all_named);
        }
        match l.acts[i] {
            Act::Acked { k, pn } => lemma_flew_found(h, l, i, k, pn),
            Act::Lost { k, pn, .. } => lemma_flew_found(h, l, i, k, pn),
            _ => {},
        }
    }
}

/// The whole lives of a run keep what is proved of loss recovery's acts.
pub proof fn lemma_decided_proved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> decided_once(h, #[trigger] whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_judged_upto(h, cfg, run, units, n);
    crate::acked_run::lemma_named_upto(h, cfg, run, units, n);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    let (ms, fs) = (whole(run, units, ls), whole_of(run, units, n));
    assert(fs.len() == ls.len()) by {
        reveal(wholes);
        reveal(lives_are);
    }
    assert forall|j: int| 0 <= j < ms.len() implies decided_once(h, #[trigger] ms[j]) by {
        assert(ms[j].acts == fs[j]);
        assert(all_judged(h, fs[j])) by {
            reveal(judged_at);
        }
        assert(all_named(h, fs[j])) by {
            reveal(crate::acked_run::named_at);
        }
        lemma_decided_is(h, ms[j]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_at(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    lemma_led_recs(h, cfg, run, units, i);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    lemma_roads_upto(h, cfg, run, units, i);
    lemma_roads_upto(h, cfg, run, units, i + 1);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    let (old, u, new, r) = (run[i], units[i], run[i + 1], led_of(run, units, i));
    let w2 = led_of(run, units, i + 1).0;
    if u matches Unit::Transmit { slot, now } && r.0.who.contains_key(slot) {
        assert(led_of(run, units, i + 1) == led_next(old, u, new, place_of(run, units, i), r));
        lemma_wrote_upto(h, cfg, run, units, i);
        lemma_wrote_upto(h, cfg, run, units, i + 1);
        assert(sends_told(new, w2) && world_ok(old, r.0)) by {
            reveal(led_at);
        }
        assert(unit_ok(old, u, new)) by {
            assert(run_ok(h, cfg, run, units));
        }
        crate::causes::lemma_transmit_acts(old, u, new, place_of(run, units, i), r);
        let j = r.0.who[u->Transmit_slot];
        assert(w2.ls[j].acts == r.0.ls[j].acts + crate::gens::chain_acts(old, u->Transmit_slot, u->Transmit_now, new));
    }
    assert(unit_chained(old, u, new, r.0, w2)) by {
        reveal(unit_chained);
    }
    reveal(unit_at);
}

} // verus!
