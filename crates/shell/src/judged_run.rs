//! `judged` over a run: the acts of recovery woven into each life (`woven::whole`) agree with its connection's recovery at every view
//! the connection is open in, so each packet is decided once, after it was sent, and counted once (master clauses B7 and B8, in part).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::acked_run::{all_named, named};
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
proof fn lemma_flights_strip(h: Seq<Ev>, a: Seq<Act>)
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
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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

#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
        if q.v_phase_spec() is Open {
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            lemma_open_starts(h, old, u, new, w, w2, fs, c);
            lemma_judged_woven(h, q.ld, new.slots[c].addrs, u is Transmit, o, b, xs, new.slots[c].addrs);
            let a = woven(q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
            lemma_pathed_judged(h, new.hist, a, b.len() as int, road(old, c), road(new, c));
        }
    }
}

/// The whole lives at view `k`.
#[verifier::spinoff_prover]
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

/// Loss recovery's ack-eliciting packet is the statement's.
proof fn lemma_elic_counts(p: SpecOutPacket)
    requires
        elic(p),
    ensures
        eliciting(p.frames),
{
}

/// What one more act adds to the packets sent.
proof fn lemma_pkts_last(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        a.len() > 0,
        0 <= i,
    ensures
        i < pkts(h, a.drop_last()).len() ==> i < pkts(h, a).len() && pkts(h, a)[i] == pkts(h, a.drop_last())[i],
        a.last() matches Act::Sent { at, ps, .. } ==> (i < ps.len() ==> {
            let n = pkts(h, a.drop_last()).len() + i;
            n < pkts(h, a).len() && pkts(h, a)[n] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i])
        }),
{
    hide(pkt_of);
}

/// What one more act adds to the packets in flight.
proof fn lemma_flights_last(h: Seq<Ev>, a: Seq<Act>, m: int)
    requires
        a.len() > 0,
        0 <= m < flights(h, a).len(),
    ensures
        m < flights(h, a.drop_last()).len() ==> flights(h, a)[m] == flights(h, a.drop_last())[m],
        m >= flights(h, a.drop_last()).len() ==> (a.last() matches Act::Sent { ps, .. } && {
            let k = m - flights(h, a.drop_last()).len();
            k < flying(ps).len() && flights(h, a)[m].p == flying(ps)[k]
        }),
{
    hide(flying);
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
    // the lists are read by the two lemmas above
    hide(pkts);
    hide(flights);
    hide(flying);
    hide(elic);
    hide(eliciting);
    let b = a.drop_last();
    assert(a.len() > 0) by {
        reveal_with_fuel(flights, 1);
    }
    lemma_flights_last(h, a, m);
    if m < flights(h, b).len() {
        let n = lemma_flew_pkt(h, b, m);
        lemma_pkts_last(h, a, n);
        n
    } else {
        let ps = a.last()->Sent_ps;
        let i = lemma_flying_in(ps, m - flights(h, b).len());
        lemma_pkts_last(h, a, i);
        lemma_elic_counts(ps[i]);
        pkts(h, b).len() + i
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
    let a = l.acts.take(i);
    let m = choose|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).p.kind == k && flights(h, a)[m].p.pn == pn && elic(flights(h, a)[m].p);
    let n = lemma_flew_pkt(h, a, m);
    lemma_pkts_cat(h, a, l.acts.skip(i));
    assert(a + l.acts.skip(i) =~= l.acts);
    let xs = pkts(h, a);
    let ys = pkts(h, l.acts);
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
            Act::Lost { k, pn } => lemma_flew_found(h, l, i, k, pn),
            _ => {},
        }
    }
}

/// The whole lives of a run keep what is proved of loss recovery's acts.
#[verifier::spinoff_prover]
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
    reveal(unit_at);
}

} // verus!
