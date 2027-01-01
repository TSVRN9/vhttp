//! What the congestion controller takes, wherever the client is (row mm-rec-paths; docs/areas/cl-recpaths.md step 3): each `Counted` act
//! of a life's whole acts takes a packet that left, counts, was decided, waits, and whose space is not discarded
//! (`paths_home::counts_right`). The first four are `judged_run`'s. For the space: recovery takes a packet only in the steps before a
//! unit's first ACK frame (`pumps_first`), where the acts discard what recovery had given up, or in a unit whose acts discard nothing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
use crate::exact::*;
use crate::home_ack::{apart_all, flew_as, lemma_flown_pkt};
use crate::home_rtt::*;
use crate::home_end::lemma_transmit_acts;
use crate::judged_run::*;
use crate::recovered::Rec;
use crate::late::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::pathed::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::takes as pumps;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::did_one;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{calm, lemma_frames_led, no_answer};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::ack::SpecAck;
use quic::api::recovery::AckTp;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_ran, log_ran};
use quictls::glue::TlsCall;

verus! {

/// The controller takes no packet of a space that the acts before discarded.
#[verifier::opaque]
pub open spec fn counted_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Counted { k, .. } ==> !discarded(h, cfg, l, a.take(i), k))
}

/// An act that discards no space.
pub open spec fn still(x: Act) -> bool {
    !(x is Opened) && !(x is Tls)
}

pub open spec fn all_still(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> still(#[trigger] xs[i])
}

pub open spec fn no_counted(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Counted)
}

/// The acts a life gets after its first `n`.
#[verifier::opaque]
pub open spec fn tail(a: Seq<Act>, n: int) -> Seq<Act> {
    a.skip(n)
}

/// The acts that a unit gives a life are none of the controller's.
#[verifier::opaque]
pub open spec fn new_acts(xs: Seq<Act>) -> bool {
    no_counted(xs)
}

/// From step `o` on, recovery takes packets only before the first mark.
#[verifier::opaque]
pub open spec fn pumps_first(r: LdRun, tx: bool, o: int) -> bool {
    forall|u: int, v: int| o <= u <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Pump ==> !marks((#[trigger] r.steps[u]).act, tx)
}

// =====================================================================================================================
// Acts
// =====================================================================================================================

/// Whether TLS and the discarded spaces stand the same after `a` and after `b`.
spec fn alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& tls(h, cfg, l, a) == tls(h, cfg, l, b)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == discarded(h, cfg, l, b, k)
}

/// Acts `x + y` with one more that discards nothing between them.
#[verifier::spinoff_prover]
proof fn lemma_still_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Seq<Act>, e: Act, y: Seq<Act>)
    requires
        still(e),
    ensures
        alike(h, cfg, l, x.push(e) + y, x + y),
{
    lemma_still_tls(h, cfg, l, x, e, y);
    let (c, d) = (x.push(e) + y, x + y);
    let n = x.len() as int;
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, c, k) == discarded(h, cfg, l, d, k) by {
        if k is Initial {
            if discarded(h, cfg, l, c, k) {
                let i = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
                assert(i != n);
                assert(c[i] == d[if i < n { i } else { i - 1 }]);
            }
            if discarded(h, cfg, l, d, k) {
                let i = choose|i: int| 0 <= i < d.len() && ((#[trigger] d[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
                assert(d[i] == c[if i < n { i } else { i + 1 }]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_still_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Seq<Act>, e: Act, y: Seq<Act>)
    requires
        still(e),
    ensures
        tls(h, cfg, l, x.push(e) + y) == tls(h, cfg, l, x + y),
    decreases y.len(),
{
    let (c, d) = (x.push(e) + y, x + y);
    if y.len() == 0 {
        assert(c =~= x.push(e) && d =~= x);
        assert(c.drop_last() =~= x && c.last() == e);
    } else {
        lemma_still_tls(h, cfg, l, x, e, y.drop_last());
        assert(c.drop_last() =~= x.push(e) + y.drop_last() && c.last() == y.last());
        assert(d.drop_last() =~= x + y.drop_last() && d.last() == y.last());
    }
}

/// Acts that discard nothing, after `a`.
#[verifier::spinoff_prover]
proof fn lemma_still_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_still(ys),
    ensures
        alike(h, cfg, l, a + ys, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies still(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_still_add(h, cfg, l, a, zs);
        let b = a + zs;
        let e = ys[ys.len() - 1];
        assert(still(e));
        lemma_still_in(h, cfg, l, b, e, Seq::empty());
        assert(b.push(e) + Seq::<Act>::empty() =~= a + ys);
        assert(b + Seq::<Act>::empty() =~= b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_still_given(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState)
    requires
        given_too(h, cfg, l, a, s),
        all_still(ys),
    ensures
        given_too(h, cfg, l, a + ys, s),
{
    lemma_still_add(h, cfg, l, a, ys);
    reveal(given_too);
}

#[verifier::spinoff_prover]
proof fn lemma_rec_still(ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        all_still(ys),
{
    assert forall|i: int| 0 <= i < ys.len() implies still(#[trigger] ys[i]) by {
        assert(is_rec(ys[i]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        counted_held(h, cfg, l, a),
        y matches Act::Counted { k, .. } ==> !discarded(h, cfg, l, a, k),
    ensures
        counted_held(h, cfg, l, a.push(y)),
{
    reveal(counted_held);
    let b = a.push(y);
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Counted { k, .. } ==> !discarded(h, cfg, l, b.take(i), k)) by {
        if i < a.len() {
            assert(b.take(i) =~= a.take(i));
            assert(b[i] == a[i]);
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        counted_held(h, cfg, l, a),
        no_counted(ys),
    ensures
        counted_held(h, cfg, l, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Counted) by {
            assert(zs[i] == ys[i]);
        }
        lemma_held_add(h, cfg, l, a, zs);
        let e = ys[ys.len() - 1];
        assert(!(e is Counted));
        lemma_held_push(h, cfg, l, a + zs, e);
        assert((a + zs).push(e) =~= a + ys);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        counted_held(h, cfg, l, a),
        !(x is Counted),
    ensures
        counted_held(h, cfg, l, put(a, x)),
{
    if !is_rec(x) {
        lemma_held_push(h, cfg, l, a, moved(a, x));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_puts(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        counted_held(h, cfg, l, b),
        no_counted(xs),
    ensures
        counted_held(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let zs = xs.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Counted) by {
            assert(zs[i] == xs[i]);
        }
        lemma_held_puts(h, cfg, l, b, zs);
        assert(!(xs[xs.len() - 1] is Counted));
        lemma_held_put(h, cfg, l, put_all(b, zs), xs.last());
    }
}

/// The act that says where the connection is discards nothing.
#[verifier::spinoff_prover]
/// The path act counts nothing.
proof fn lemma_held_strayed(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    requires
        counted_held(h, cfg, l, g),
    ensures
        counted_held(h, cfg, l, strayed(old, u, new, c, g)),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let y = g.push(Act::Path { to: road(new, c) });
        reveal(counted_held);
        assert forall|m: int| 0 <= m < y.len() implies ((#[trigger] y[m]) matches Act::Counted { k, .. } ==> !discarded(h, cfg, l, y.take(m), k)) by {
            if m < g.len() {
                assert(y[m] == g[m]);
                assert(y.take(m) =~= g.take(m));
            }
        }
    }
}

proof fn lemma_held_pathed(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        counted_held(h, cfg, l, a),
        0 <= n,
    ensures
        counted_held(h, cfg, l, pathed(g, a, n, from, to)),
{
    reveal(pathed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    let e = Act::Path { to };
    if i > 0 && went(g, a, n, from) != to {
        let c = turned(a, i, to);
        assert(c =~= a.take(i).push(e) + a.skip(i));
        reveal(counted_held);
        assert forall|m: int| 0 <= m < c.len() implies ((#[trigger] c[m]) matches Act::Counted { k, .. } ==> !discarded(h, cfg, l, c.take(m), k)) by {
            if m < i {
                assert(c[m] == a[m]);
                assert(c.take(m) =~= a.take(m));
            } else if m > i {
                let v = m - 1;
                assert(c[m] == a[v]);
                let (x, y) = (a.take(i), a.skip(i).take(v - i));
                assert(c.take(m) =~= x.push(e) + y);
                assert(a.take(v) =~= x + y);
                lemma_still_in(h, cfg, l, x, e, y);
            }
        }
    }
}

// =====================================================================================================================
// Recovery's steps
// =====================================================================================================================

/// Step `v`, the acts so far discarding what recovery had given up if it takes a packet.
#[verifier::spinoff_prover]
proof fn lemma_held_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        counted_held(h, cfg, l, a),
        r.steps[v].act is Pump ==> given_too(h, cfg, l, a, r.at(v)),
    ensures
        counted_held(h, cfg, l, a + step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs)),
{
    let (s, act, t) = (r.at(v), r.steps[v].act, r.at(v + 1));
    assert(t == r.steps[v].to);
    let (ys, d, p) = (step_acts(s, act, t, addrs), quic::api_spec::ld_fold::detects(s, act), pumps(s, act));
    quic::api_spec::ld_thm::lemma_at(r, v);
    quic::api_spec::ld_thm::lemma_shaped(r, v);
    quic::api_spec::ld_fate::lemma_picks(s, act, t);
    lemma_step_is(s, act, t, addrs);
    if d.len() > 0 {
        assert forall|m: int| 0 <= m < ys.len() implies !((#[trigger] ys[m]) is Counted) by {
            assert(ys[m] == verdict(d[m], s.v.rtt));
        }
        lemma_held_add(h, cfg, l, a, ys);
    } else if p.len() > 0 && quic::api_spec::ld_fate::live(s.v, p[0]) {
        let k = space_kind(p[0].space);
        assert(act is Pump && s.v.teardown == 0 && s.v.backlog.len() > 0);
        lemma_front_live(h, cfg, l, a, r, v);
        assert(!discarded(h, cfg, l, a, k)) by {
            assert(p[0].space == s.v.backlog[0].space && p[0].gen == s.v.backlog[0].gen);
        }
        let zs = ys.skip(1);
        assert(!discarded(h, cfg, l, a, ys[0]->Counted_k));
        lemma_held_push(h, cfg, l, a, ys[0]);
        assert forall|m: int| 0 <= m < zs.len() implies !((#[trigger] zs[m]) is Counted) by {
            assert(zs[m] == ys[m + 1]);
            assert(idle_act(ys[m + 1]));
        }
        lemma_held_add(h, cfg, l, a.push(ys[0]), zs);
        assert(a + ys =~= a.push(ys[0]) + zs);
    } else {
        assert forall|m: int| 0 <= m < ys.len() implies !((#[trigger] ys[m]) is Counted) by {
            assert(idle_act(ys[m]));
        }
        lemma_held_add(h, cfg, l, a, ys);
    }
}

/// Steps `i` to `j`.
#[verifier::spinoff_prover]
proof fn lemma_held_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        counted_held(h, cfg, l, a),
        (forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump)) || given_too(h, cfg, l, a, r.at(i)),
    ensures
        counted_held(h, cfg, l, a + run_acts(r, addrs, i, j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        lemma_held_range(h, cfg, l, a, r, addrs, i, j - 1);
        let zs = run_acts(r, addrs, i, j - 1);
        let c = a + zs;
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        assert(a + run_acts(r, addrs, i, j) =~= c + ys);
        if r.steps[j - 1].act is Pump {
            lemma_steps_rec(r, addrs, i, j - 1);
            lemma_rec_still(zs);
            lemma_given_on(h, cfg, l, a, r, i, j - 1);
            lemma_still_given(h, cfg, l, a, zs, r.at(j - 1));
        }
        lemma_held_step(h, cfg, l, c, r, j - 1, addrs);
    }
}

/// ... as `join` puts them.
#[verifier::spinoff_prover]
proof fn lemma_held_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        counted_held(h, cfg, l, a),
        (forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump)) || given_too(h, cfg, l, a, r.at(i)),
    ensures
        counted_held(h, cfg, l, join(a, run_acts(r, addrs, i, j))),
        forall|s: LdState| given_too(h, cfg, l, a, s) ==> #[trigger] given_too(h, cfg, l, join(a, run_acts(r, addrs, i, j)), s),
{
    lemma_held_range(h, cfg, l, a, r, addrs, i, j);
    lemma_steps_rec(r, addrs, i, j);
    lemma_rec_still(run_acts(r, addrs, i, j));
    assert forall|s: LdState| given_too(h, cfg, l, a, s) implies #[trigger] given_too(h, cfg, l, join(a, run_acts(r, addrs, i, j)), s) by {
        lemma_still_given(h, cfg, l, a, run_acts(r, addrs, i, j), s);
    }
}

/// The first mark from `o` is one, if it is a step.
#[verifier::spinoff_prover]
proof fn lemma_mark_marks(r: LdRun, tx: bool, o: int)
    requires
        0 <= o <= r.steps.len(),
    ensures
        o <= nth_mark(r.steps, tx, o, 0) <= r.steps.len(),
        nth_mark(r.steps, tx, o, 0) < r.steps.len() ==> marks(r.steps[nth_mark(r.steps, tx, o, 0)].act, tx),
    decreases r.steps.len() - o,
{
    if o < r.steps.len() && !marks(r.steps[o].act, tx) {
        lemma_mark_marks(r, tx, o + 1);
    }
}

/// No packet is taken once the first mark is past.
#[verifier::spinoff_prover]
proof fn lemma_past_first(r: LdRun, tx: bool, o: int, i: int, j: int)
    requires
        0 <= o <= r.steps.len(),
        pumps_first(r, tx, o),
        nth_mark(r.steps, tx, o, 0) <= i,
        j <= r.steps.len(),
    ensures
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump),
{
    lemma_mark_marks(r, tx, o);
    reveal(pumps_first);
    let u = nth_mark(r.steps, tx, o, 0);
    assert forall|v: int| i <= v < j implies !((#[trigger] r.steps[v]).act is Pump) by {
        if r.steps[v].act is Pump {
            assert(marks(r.steps[u].act, tx));
        }
    }
}

// =====================================================================================================================
// The weave
// =====================================================================================================================

/// What the steps of a unit's weave need: the acts before the unit discard what recovery had given up, and either the unit's acts discard
/// nothing or recovery takes packets only before the first of its marks.
#[verifier::opaque]
pub open spec fn may_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= o <= r.steps.len()
    &&& counted_held(h, cfg, l, b)
    &&& given_too(h, cfg, l, b, r.at(o))
    &&& new_acts(xs)
    &&& all_still(xs) || pumps_first(r, tx, o)
}

#[verifier::spinoff_prover]
proof fn lemma_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        counted_held(h, cfg, l, b),
        given_too(h, cfg, l, b, r.at(o)),
        new_acts(xs),
        all_still(xs) || pumps_first(r, tx, o),
    ensures
        may_weave(h, cfg, l, r, tx, o, b, xs),
{
    reveal(may_weave);
}

#[verifier::spinoff_prover]
proof fn lemma_held_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        may_weave(h, cfg, l, r, tx, o, b, xs),
        0 <= n <= xs.len(),
    ensures
        counted_held(h, cfg, l, weave(r, addrs, tx, o, b, xs, n)),
        all_still(xs) ==> given_too(h, cfg, l, weave(r, addrs, tx, o, b, xs, n), r.at(o)),
        o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        stop(r, tx, o, xs, 0) <= stop(r, tx, o, xs, n),
    decreases n,
{
    reveal(new_acts);
    reveal(may_weave);
    reveal(new_acts);
    let j = stop(r, tx, o, xs, n);
    lemma_nth_mono(r.steps, tx, o, 0, marks_in(xs, tx, n));
    if n == 0 {
        assert(marks_in(xs, tx, 0) == 0);
        lemma_held_run(h, cfg, l, b, r, addrs, o, j);
    } else {
        lemma_held_weave(h, cfg, l, r, addrs, tx, o, b, xs, n - 1);
        let (a, x) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        lemma_far_on(r, tx, o, xs, n);
        lemma_held_put(h, cfg, l, a, x);
        let c = put(a, x);
        if all_still(xs) {
            assert(still(x));
            if !is_rec(x) {
                let ys = seq![moved(a, x)];
                assert(c =~= a + ys);
                assert(all_still(ys));
                lemma_still_given(h, cfg, l, a, ys, r.at(o));
            }
            lemma_given_on(h, cfg, l, c, r, o, i);
            assert(given_too(h, cfg, l, c, r.at(i)));
        } else {
            lemma_nth_mono(r.steps, tx, o, 0, marks_in(xs, tx, n - 1));
            assert(marks_in(xs, tx, 0) == 0);
            lemma_past_first(r, tx, o, i, j);
        }
        lemma_held_run(h, cfg, l, c, r, addrs, i, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_far_on(r: LdRun, tx: bool, o: int, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        0 < n <= xs.len(),
    ensures
        stop(r, tx, o, xs, n - 1) <= stop(r, tx, o, xs, n),
{
    lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
}

#[verifier::spinoff_prover]
proof fn lemma_held_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        may_weave(h, cfg, l, r, tx, o, b, xs),
    ensures
        counted_held(h, cfg, l, woven(r, addrs, tx, o, b, xs)),
{
    reveal(may_weave);
    let n = xs.len() as int;
    lemma_held_weave(h, cfg, l, r, addrs, tx, o, b, xs, n);
    let a = weave(r, addrs, tx, o, b, xs, n);
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    if all_still(xs) {
        lemma_given_on(h, cfg, l, a, r, o, i);
    } else {
        assert(marks_in(xs, tx, 0) == 0);
        lemma_past_first(r, tx, o, i, j);
    }
    lemma_held_run(h, cfg, l, a, r, addrs, i, j);
}

// =====================================================================================================================
// What a call that hears does of recovery takes no packet
// =====================================================================================================================

/// `n` went on from `o` with no packet taken.
spec fn untaken(o: LdRun, n: LdRun) -> bool {
    n.grew(o) && forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Pump)
}

#[verifier::spinoff_prover]
proof fn lemma_untaken_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        untaken(a, b),
        untaken(b, c),
    ensures
        untaken(a, c),
{
    quic::api_spec::ld_run::lemma_grew_trans(a, b, c);
    reveal(LdRun::grew);
    assert forall|v: int| a.steps.len() <= v < c.steps.len() implies !((#[trigger] c.steps[v]).act is Pump) by {
        if v < b.steps.len() {
            assert(c.steps.take(b.steps.len() as int)[v] == c.steps[v] || c.steps.subrange(0, b.steps.len() as int)[v] == c.steps[v]);
            assert(b.steps[v] == c.steps[v]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_idle_untaken(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        untaken(o, n),
{
    reveal(ld_idle);
    reveal(LdRun::grew);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Pump) by {
        assert(no_frames(n.steps[v].act));
    }
}

/// One frame.
#[verifier::spinoff_prover]
proof fn lemma_frame_untaken(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        untaken(o, n),
{
    reveal(LdRun::grew);
    match x.1 {
        SpecFrame::Ack(f) => {
            let xs = seq![x];
            assert(no_answer(xs));
            assert(ld_frames(o, n, xs, now, tp)) by {
                lemma_idle_refl(o);
                lemma_idle_refl(n);
                lemma_frames_nil(o, o, xs.drop_last(), now, tp);
                reveal_with_fuel(ld_frames, 1);
                assert(xs.last() == x);
                assert(ld_frames(o, o, xs.drop_last(), now, tp) && ld_frame(o, n, xs.last(), now, tp) && ld_idle(n, n));
            }
            lemma_frames_led(o, n, xs, now, tp);
        },
        SpecFrame::PathResponse(_) => {
            if n != o {
                let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
                assert(n.steps =~= o.steps.push(n.steps.last()));
                assert(n.steps.last().act == (LdAct::Reset { q }));
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_frames_untaken(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        untaken(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_untaken(o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_untaken(o, a, xs.drop_last(), now, tp);
        lemma_frame_untaken(a, b, xs.last(), now, tp);
        lemma_idle_untaken(b, n);
        lemma_untaken_trans(o, a, b);
        lemma_untaken_trans(o, b, n);
    }
}

/// The entries of a log take no packet.
#[verifier::spinoff_prover]
proof fn lemma_log_untaken(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        untaken(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_untaken(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        lemma_log_untaken(o, m, b.drop_last(), i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                lemma_frames_untaken(m, n, quic::api_spec::ld_frames::of_kind(p.kind, p.frames), now, ack_tp_in(b.drop_last().take(seen as int)));
            },
            _ => {
                lemma_idle_untaken(m, n);
            },
        }
        lemma_untaken_trans(o, m, n);
    }
}

/// So a call that hears takes packets only in the steps before the first packet's.
#[verifier::spinoff_prover]
proof fn lemma_heard_first(e: LdRun, m: LdRun, r: LdRun, log: Seq<TlsCall>, i: nat, now: u64)
    requires
        calm(e, m),
        log_ran(m, r, log, i, now),
    ensures
        r.grew(e),
        pumps_first(r, false, e.steps.len() as int),
{
    lemma_log_untaken(m, r, log, i, now);
    reveal(calm);
    quic::api_spec::ld_run::lemma_grew_trans(e, m, r);
    reveal(LdRun::grew);
    reveal(pumps_first);
    let o = e.steps.len() as int;
    assert forall|u: int, v: int| o <= u <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Pump implies !marks((#[trigger] r.steps[u]).act, false) by {
        assert(v < m.steps.len());
        assert(r.steps.subrange(0, m.steps.len() as int)[u] == r.steps[u]);
        assert(m.steps[u] == r.steps[u]);
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// The whole lives `fs` at a view.
#[verifier::opaque]
pub open spec fn counted_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, fs: Seq<Seq<Act>>) -> bool {
    fs.len() <= ls.len() && forall|j: int| 0 <= j < fs.len() ==> counted_held(h, cfg, ls[j], #[trigger] fs[j])
}

/// The lives before a unit have the parameters of those after it.
#[verifier::spinoff_prover]
proof fn lemma_tps_prev(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
    ensures
        tps_as(led_of(run, units, i).0, ls),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_step(h, cfg, run, units, i);
    assert forall|x: int| 0 <= x < w.ls.len() implies (#[trigger] w.ls[x]).tp == ls[x].tp by {
        assert(life_grows(w.ls[x], w2.ls[x]));
        assert(w2.ls[x].tp == ls[x].tp);
    }
}

/// Of one life.
#[verifier::spinoff_prover]
proof fn lemma_counted_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, fs: Seq<Seq<Act>>, j: int)
    requires
        counted_at(h, cfg, ls, fs),
        0 <= j < fs.len(),
    ensures
        counted_held(h, cfg, ls[j], fs[j]),
{
    reveal(counted_at);
}

/// The slot that was there may weave: what the unit gave its life.
#[verifier::spinoff_prover]
proof fn lemma_may_tail(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, l: Life, r: LdRun, o: int, b: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        j == led_of(run, units, i + 1).0.who[c],
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        0 <= n <= led_of(run, units, i + 1).0.ls[j].acts.len(),
        n == led_of(run, units, i).0.ls[j].acts.len(),
        r == run[i + 1].slots[c].q.h3s.conn.ld,
        o == run[i].slots[c].q.h3s.conn.ld.steps.len() as int,
        ld_ok(r),
        0 <= o <= r.steps.len(),
        counted_held(h, cfg, l, b),
        given_too(h, cfg, l, b, r.at(o)),
    ensures
        may_weave(h, cfg, l, r, units[i] is Transmit, o, b, tail(led_of(run, units, i + 1).0.ls[j].acts, n)),
{
    hide(server_ok_run);
    let xs = tail(led_of(run, units, i + 1).0.ls[j].acts, n);
    lemma_unit_xs(h, cfg, run, units, i, c);
    lemma_no_counted(h, cfg, run, units, i + 1, j, n, xs);
    lemma_may(h, cfg, l, r, units[i] is Transmit, o, b, xs);
}

/// Of the slot that was there: the life it goes on with, its history, and what its last record held of the controller.
#[verifier::spinoff_prover]
proof fn lemma_given_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (o, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            &&& w2.who[c] == j
            &&& 0 <= j < w.ls.len()
            &&& j < w2.ls.len()
            &&& j < whole_of(run, units, i).len()
            &&& w.ls[j].acts.len() <= w2.ls[j].acts.len()
            &&& ld_ok(r)
            &&& 0 <= o.steps.len() <= r.steps.len()
            &&& given_too(h, cfg, ls[j], whole_of(run, units, i)[j], r.at(o.steps.len() as int))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let j = w.who[c];
    let (o, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let b = fs[j];
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    lemma_tps_prev(h, cfg, ls, run, units, i);
    crate::home_tally::lemma_home_tally(h, cfg, ls, run, units, i, c);
    quic::api_spec::ld_run::lemma_grew_refl(o);
    quic::api_spec::ld_after::lemma_before(o, o, r);
    assert(given_too(h, cfg, ls[j], b, r.at(o.steps.len() as int))) by {
        reveal(given_too);
    }
    lemma_unit_grew(h, old, u, new, w, w2, j);
}

/// The slot that was there may weave.
#[verifier::spinoff_prover]
proof fn lemma_may_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w2.who[c];
            may_weave(h, cfg, ls[j], new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int,
                whole_of(run, units, i)[j], tail(w2.ls[j].acts, w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    lemma_given_at(h, cfg, ls, run, units, i, c);
    let j = w.who[c];
    let (o, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
    lemma_counted_of(h, cfg, ls, fs, j);
    lemma_may_tail(h, cfg, run, units, i, c, j, ls[j], r, o.steps.len() as int, fs[j], w.ls[j].acts.len() as int);
}

/// What the unit's acts of a slot that was there are.
#[verifier::spinoff_prover]
proof fn lemma_unit_xs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w2.who[c];
            let xs = tail(w2.ls[j].acts, w.ls[j].acts.len() as int);
            all_still(xs) || pumps_first(new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int)
        }),
{
    hide(server_ok_run);
    reveal(tail);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    if crate::home_unit::hears(old, u, new, c) {
        assert(old.slots[c].q.h3s.conn.rs is Some) by {
            reveal(crate::recs::conn_rec);
        }
        assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
            reveal(starts_at);
        }
        crate::home_tally::lemma_tally_upto_gone(h, cfg, run, units, i, c);
        crate::home_tally::lemma_unit_moves(old, u, new, c);
        let t = choose|t: u64| #[trigger] quictls::qsg::went::went(old.slots[c].q, new.slots[c].q, t);
        let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
        let now = clamped(t, old.slots[c].q.h3s.conn.now);
        let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, new.slots[c].q.log, old.slots[c].q.log.len(), now);
        lemma_heard_first(e, m, r, new.slots[c].q.log, old.slots[c].q.log.len(), now);
        assert(!(u is Transmit)) by {
            reveal(crate::home_unit::hears);
        }
    } else {
        assert(crate::home_unit::acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        crate::home_unit::lemma_more_quiet(old, u, new, w, w2, c);
        assert forall|v: int| 0 <= v < xs.len() implies still(#[trigger] xs[v]) by {
            if !(u is Observe && u->e is Clock) {
                assert(crate::home_run::sent_or_said(xs[v]));
            }
        }
    }
}

/// Before a life's first act nothing is taken or discarded.
#[verifier::spinoff_prover]
proof fn lemma_born_empty(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: LdState)
    ensures
        counted_held(h, cfg, l, Seq::empty()),
        given_too(h, cfg, l, Seq::empty(), s),
{
    let z = Seq::<Act>::empty();
    reveal(counted_held);
    reveal(given_too);
    assert(tls(h, cfg, l, z).0 == tls_new());
    assert forall|k: PacketKind| !#[trigger] discarded(h, cfg, l, z, k) by {}
}

/// The acts of a life, from any of them on, are none of recovery's.
#[verifier::spinoff_prover]
proof fn lemma_no_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, n: int, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        0 <= n <= led_of(run, units, k).0.ls[j].acts.len(),
        xs == tail(led_of(run, units, k).0.ls[j].acts, n),
    ensures
        new_acts(xs),
{
    hide(server_ok_run);
    reveal(tail);
    reveal(new_acts);
    let a = led_of(run, units, k).0.ls[j].acts;
    crate::plain::lemma_plain_upto(h, cfg, run, units, k);
    assert(plain_acts(a)) by {
        reveal(crate::plain::all_plain);
    }
    reveal(plain_acts);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Counted) by {
        assert(xs[v] == a[n + v]);
        assert(!is_rec(a[n + v]));
    }
}

/// The slot that the datagram made may weave.
#[verifier::spinoff_prover]
proof fn lemma_may_born(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_acts(xs),
    ensures
        may_weave(h, cfg, l, run[i + 1].slots[c].q.h3s.conn.ld, units[i] is Transmit, 0, Seq::empty(), xs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_judged_upto(h, cfg, run, units, i);
    let q = new.slots[c].q;
    let r = q.h3s.conn.ld;
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c)) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let e = quictls::qsg::rans::lemma_ran_accept(d, 0, now, rk, tp, q, ev);
    lemma_log_untaken(e, r, q.log, 1, now);
    assert(pumps_first(r, u is Transmit, 0)) by {
        reveal(pumps_first);
        reveal(LdRun::grew);
    }
    lemma_born_empty(h, cfg, l, r.at(0));
    lemma_may(h, cfg, l, r, u is Transmit, 0, Seq::empty(), xs);
}

#[verifier::spinoff_prover]
proof fn lemma_leader(w: World, j: int)
    requires
        led(w, j),
    ensures
        w.who.contains_key(leader(w, j)),
        w.who[leader(w, j)] == j,
{
}

/// A slot whose connection the lives did not have is one the unit made, and so is its life.
#[verifier::spinoff_prover]
proof fn lemma_slot_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
    ensures
        !run[i].slots.contains_key(c),
        led_of(run, units, i + 1).0.who[c] >= led_of(run, units, i).0.ls.len(),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
    let w2 = led_of(run, units, i + 1).0;
    assert(w2.who.dom().contains(c));
    assert(new.slots.dom().contains(c));
}

/// Life `j` after a unit that leaves it a slot with an open connection.
#[verifier::spinoff_prover]
proof fn lemma_life_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, l: Life, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        n == if j < led_of(run, units, i).0.ls.len() { led_of(run, units, i).0.ls[j].acts.len() as int } else { 0 },
        b == if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::<Act>::empty() },
        n <= led_of(run, units, i + 1).0.ls[j].acts.len(),
        xs == tail(led_of(run, units, i + 1).0.ls[j].acts, n),
        new_acts(xs),
        counted_held(h, cfg, l, b),
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        l == ls[j],
        led(led_of(run, units, i + 1).0, j),
        run[i + 1].slots[leader(led_of(run, units, i + 1).0, j)].q.h3s.conn.v_phase_spec() is Open,
    ensures
        counted_held(h, cfg, l, whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i))[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let c = leader(w2, j);
    lemma_leader(w2, j);
    let r = new.slots[c].q.h3s.conn.ld;
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    assert(w.who.contains_key(c) ==> old.slots.contains_key(c) && w.who[c] == j && j < w.ls.len()) by {
        if w.who.contains_key(c) {
            lemma_same_who(h, old, u, new, w, w2, c);
        }
    }
    if !w.who.contains_key(c) {
        lemma_slot_born(h, cfg, run, units, i, c);
    }
    if w.who.contains_key(c) {
        lemma_may_on(h, cfg, ls, run, units, i, c);
    } else {
        lemma_may_born(h, cfg, l, run, units, i, c, xs);
    }
    lemma_held_woven(h, cfg, l, r, new.slots[c].addrs, u is Transmit, o, b, xs);
    let a = woven(r, new.slots[c].addrs, u is Transmit, o, b, xs);
    assert(xs == w2.ls[j].acts.skip(n)) by {
        reveal(tail);
    }
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_held_pathed(h, cfg, l, new.hist, a, b.len() as int, road(old, c), road(new, c));
    lemma_held_strayed(h, cfg, l, old, u, new, c, pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)));
}

/// The history before the ending packet goes on from the view's, and any step of the backlog's there comes before the first mark.
#[verifier::spinoff_prover]
proof fn lemma_first_pumps(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram && cut_there(old, u->Datagram_now, new, c) || u is Pump && crate::woven::pump_there(old, u->Pump_now, new, c),
    ensures
        ({
            let (e, z) = (old.slots[c].q.h3s.conn.ld, weave_ld(old, u, new, c));
            z.grew(e) && pumps_first(z, false, e.steps.len() as int)
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let e = p.h3s.conn.ld;
    let z = weave_ld(old, u, new, c);
    if u is Datagram {
        let now = u->Datagram_now;
        assert(cut_history(old, now, new, c, z));
        let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
        lemma_log_untaken(e, z, q.log.take(k), p.log.len(), clamped(now, p.h3s.conn.now));
        reveal(pumps_first);
        reveal(LdRun::grew);
    } else {
        let now = u->Pump_now;
        assert(crate::woven::pump_history(old, now, new, c, z));
        let t = clamped(now, p.h3s.conn.now);
        let (k, f, m, v) = choose|k: int, f: int, m: LdRun, v: quictls::api_spec::qs_view::SpecQuicServer|
            quictls::qsg::fed_one::last_got(p.log, q.log, k) && q.log[k]->Got_seen <= k && #[trigger] quictls::qsg::fed_one::fed_cut(p, q, k, f, m, z, v, t);
        assert(quictls::qsg::fed_one::fed_cut(p, q, k, f, m, z, v, t));
        lemma_pumps_then(e, m, z, q.log.take(k), p.log.len(), t);
    }
}

/// The backlog's steps, then a log's entries.
#[verifier::spinoff_prover]
proof fn lemma_pumps_then(e: LdRun, m: LdRun, z: LdRun, log: Seq<TlsCall>, i: nat, t: u64)
    requires
        quic::api_spec::ld_path::calm(e, m),
        quictls::qsg::fed_one::pumps_alone(e, m),
        log_ran(m, z, log, i, t),
    ensures
        z.grew(e),
        pumps_first(z, false, e.steps.len() as int),
{
    lemma_log_untaken(m, z, log, i, t);
    assert(m.grew(e)) by {
        reveal(quic::api_spec::ld_path::calm);
    }
    let o = e.steps.len() as int;
    assert(z.grew(e) && e.steps.len() <= m.steps.len() <= z.steps.len() && forall|v: int| 0 <= v < m.steps.len() ==> #[trigger] z.steps[v] == m.steps[v]) by {
        reveal(LdRun::grew);
        assert(z.steps.subrange(0, e.steps.len() as int) =~= e.steps);
        assert(z.steps.subrange(0, m.steps.len() as int) == m.steps);
        assert forall|v: int| 0 <= v < m.steps.len() implies #[trigger] z.steps[v] == m.steps[v] by {
            assert(z.steps.subrange(0, m.steps.len() as int)[v] == z.steps[v]);
        }
    }
    assert(pumps_first(z, false, o)) by {
        reveal(pumps_first);
        assert forall|a: int, b: int| o <= a <= b < z.steps.len() && (#[trigger] z.steps[b]).act is Pump implies !marks((#[trigger] z.steps[a]).act, false) by {
            if b < m.steps.len() {
                assert(z.steps[a] == m.steps[a]);
                assert(m.steps[a].act is Pump);
            }
        }
    }
}

/// Life `j` after the datagram that ended its connection: its packets in front of the ending one, woven by the history before that one.
#[verifier::spinoff_prover]
proof fn lemma_life_cut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        n == if j < led_of(run, units, i).0.ls.len() { led_of(run, units, i).0.ls[j].acts.len() as int } else { 0 },
        b == if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::<Act>::empty() },
        xs == tail(led_of(run, units, i + 1).0.ls[j].acts, n),
        new_acts(xs),
    ensures
        counted_held(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    let c = leader(w2, j);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    lemma_counted_of(h, cfg, ls, fs, j);
    let e = old.slots[c].q.h3s.conn.ld;
    let z = weave_ld(old, u, new, c);
    let o = e.steps.len() as int;
    assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(ending_unit);
    }
    lemma_tps_prev(h, cfg, ls, run, units, i);
    crate::home_tally::lemma_home_tally(h, cfg, ls, run, units, i, c);
    assert(ending_unit(old, new, c) && (u is Datagram && cut_there(old, u->Datagram_now, new, c) || u is Pump && crate::woven::pump_there(old, u->Pump_now,
        new, c)));
    lemma_first_pumps(old, u, new, c);
    assert(z.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(given_too(h, cfg, ls[j], b, z.at(o))) by {
        reveal(given_too);
    }
    lemma_may(h, cfg, ls[j], z, false, o, b, xs);
    lemma_held_woven(h, cfg, ls[j], z, new.slots[c].addrs, false, o, b, xs);
    assert(xs == w2.ls[j].acts.skip(w.ls[j].acts.len() as int)) by {
        reveal(tail);
    }
}

/// Life `j` before the unit.
#[verifier::spinoff_prover]
proof fn lemma_held_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        counted_held(h, cfg, ls[j], whole_of(run, units, i)[j]),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(whole_of(run, units, i).len() == led_of(run, units, i).0.ls.len()) by {
        reveal(wholes);
    }
    lemma_counted_of(h, cfg, ls, whole_of(run, units, i), j);
}

/// Datagrams sent are none of the controller's.
proof fn lemma_sent_uncounted(xs: Seq<Act>, k: int)
    requires
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        0 <= k <= xs.len(),
    ensures
        no_counted(xs),
        no_counted(xs.skip(k)),
{
    assert forall|v: int| 0 <= v < xs.len() - k implies !((#[trigger] xs.skip(k)[v]) is Counted) by {
        assert(xs.skip(k)[v] == xs[k + v]);
    }
}

/// Life `j` after a unit that leaves it none.
#[verifier::spinoff_prover]
proof fn lemma_life_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            counted_held(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
        }),
{
    hide(server_ok_run);
    let (w, w2, b) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    let j = w.who[c];
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if y.n <= m {
        lemma_held_before(h, cfg, ls, run, units, i, j);
        lemma_sent_uncounted(xs, 0);
        lemma_held_puts(h, cfg, ls[j], b, xs);
    } else {
        let k = y.n - m;
        assert(j < w2.ls.len()) by {
            lemma_led_step(h, cfg, run, units, i);
        }
        lemma_held_ended(h, cfg, ls, run, units, i, c, y, xs.take(k));
        lemma_sent_uncounted(xs, k);
        lemma_held_puts(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, xs.take(k)), xs.skip(k));
    }
}

/// Life `j` after a unit that leaves it none.
/// The datagrams of a transmit that ended its connection, from before it did, woven with recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_held_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec, zs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        led_of(run, units, i).0.who[c] < led_of(run, units, i + 1).0.ls.len(),
        ld_ok(y.r),
        y.r.grew(run[i].slots[c].q.h3s.conn.ld),
        forall|v: int| 0 <= v < zs.len() ==> (#[trigger] zs[v]) is Sent,
    ensures
        counted_held(h, cfg, ls[led_of(run, units, i).0.who[c]], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int,
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]], zs)),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    let j = w.who[c];
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    lemma_counted_of(h, cfg, ls, fs, j);
    lemma_tps_prev(h, cfg, ls, run, units, i);
    crate::home_tally::lemma_home_tally(h, cfg, ls, run, units, i, c);
    assert(y.r.at(o) == e.now_state() && o <= y.r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(given_too(h, cfg, ls[j], fs[j], y.r.at(o))) by {
        reveal(given_too);
    }
    assert(new_acts(zs) && all_still(zs)) by {
        reveal(new_acts);
        assert forall|v: int| 0 <= v < zs.len() implies still(#[trigger] zs[v]) && !(zs[v] is Counted) by {
            assert(zs[v] is Sent);
        }
    }
    lemma_may(h, cfg, ls[j], y.r, true, o, fs[j], zs);
    lemma_held_woven(h, cfg, ls[j], y.r, y.addrs, true, o, fs[j], zs);
}

#[verifier::spinoff_prover]
proof fn lemma_life_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, l: Life, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        l == ls[j],
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        n == if j < led_of(run, units, i).0.ls.len() { led_of(run, units, i).0.ls[j].acts.len() as int } else { 0 },
        b == if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::<Act>::empty() },
        n <= led_of(run, units, i + 1).0.ls[j].acts.len(),
        xs == tail(led_of(run, units, i + 1).0.ls[j].acts, n),
        new_acts(xs),
        counted_held(h, cfg, l, b),
        !(led(led_of(run, units, i + 1).0, j) && run[i + 1].slots[leader(led_of(run, units, i + 1).0, j)].q.h3s.conn.v_phase_spec() is Open),
        !(led(led_of(run, units, i + 1).0, j) && units[i] is Transmit && units[i]->Transmit_slot == leader(led_of(run, units, i + 1).0, j)
            && ending_unit(run[i], run[i + 1], units[i]->Transmit_slot)),
        !cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        counted_held(h, cfg, l, whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i))[j]),
{
    hide(server_ok_run);
    reveal(new_acts);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let l2 = w2.ls[j].acts;
    if ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_leader(w2, j);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(w.who.contains_key(c) && w.who[c] == j && old.slots.contains_key(c)) by {
            lemma_unit_at(h, cfg, run, units, i);
        }
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open && !(new.slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
            reveal(ending_unit);
        }
        assert(xs == l2.skip(n)) by {
            reveal(tail);
        }
        let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
        if y.n <= n {
            lemma_held_puts(h, cfg, l, b, xs);
        } else {
            let k = y.n - n;
            let (zs, us) = (xs.take(k), xs.skip(k));
            lemma_held_ended(h, cfg, ls, run, units, i, c, y, zs);
            let g = woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
            assert(new_acts(us)) by {
                assert forall|v: int| 0 <= v < us.len() implies !((#[trigger] us[v]) is Counted) by {
                    assert(us[v] == xs[k + v]);
                }
            }
            lemma_held_puts(h, cfg, l, g, us);
        }
    } else {
        assert(!ends_here(old, u, new, w2, j));
        lemma_put_shape(old, u, new, w, w2, fs, j);
        assert(xs == l2.skip(n)) by {
            reveal(tail);
        }
        lemma_held_puts(h, cfg, l, b, xs);
    }
}

/// Life `j` after a unit.
#[verifier::spinoff_prover]
proof fn lemma_life_counted(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        counted_at(h, cfg, ls, whole_of(run, units, i)),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
    ensures
        counted_held(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let l = ls[j];
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let b = if j < w.ls.len() { fs[j] } else { Seq::<Act>::empty() };
    let xs = tail(w2.ls[j].acts, n);
    if j < w.ls.len() {
        lemma_counted_of(h, cfg, ls, fs, j);
        lemma_unit_grew(h, old, u, new, w, w2, j);
    } else {
        assert(counted_held(h, cfg, l, b)) by {
            reveal(counted_held);
        }
    }
    lemma_no_counted(h, cfg, run, units, i + 1, j, n, xs);
    assert(whole_of(run, units, i + 1)[j] == whole_next(old, u, new, w, w2, fs)[j]);
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        lemma_life_open(h, cfg, ls, run, units, i, j, l, b, xs, n);
    } else if led(w2, j) && u is Transmit && u->Transmit_slot == leader(w2, j) && ending_unit(old, new, u->Transmit_slot) {
        let c = leader(w2, j);
        lemma_leader(w2, j);
        assert(old.slots.contains_key(c) && old.slots[c].q.h3s.conn.v_phase_spec() is Open && !(new.slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
            reveal(ending_unit);
        }
        assert(w.who.contains_key(c)) by {
            reveal(unit_at);
            assert(old.slots.dom().contains(c));
            assert(w.who.dom().contains(c));
        }
        lemma_same_who(h, old, u, new, w, w2, c);
        lemma_life_ended(h, cfg, ls, run, units, i, c);
    } else if cuts_here(old, u, new, w2, j) {
        lemma_life_cut(h, cfg, ls, run, units, i, j, b, xs, n);
    } else {
        lemma_life_shut(h, cfg, ls, run, units, i, j, l, b, xs, n);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// At every view, of the lives as they came to be.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
    ensures
        counted_at(h, cfg, ls, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(counted_at);
    } else {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_tps_prev(h, cfg, ls, run, units, i);
        lemma_counted_upto(h, cfg, ls, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        let gs = whole_of(run, units, k);
        assert(gs.len() == w2.ls.len()) by {
            reveal(wholes);
        }
        assert forall|j: int| 0 <= j < gs.len() implies counted_held(h, cfg, ls[j], #[trigger] gs[j]) by {
            lemma_life_counted(h, cfg, ls, run, units, i, j);
        }
        reveal(counted_at);
    }
}

/// A packet that the controller took had left before some act of those before: a `Counted` act was decided, and what was decided flew.
#[verifier::spinoff_prover]
proof fn lemma_counted_flew(h: Seq<Ev>, a: Seq<Act>, m: int, k: PacketKind, pn: u64) -> (i: int)
    requires
        0 <= m < a.len(),
        a[m] matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn,
        all_judged(h, a),
    ensures
        0 <= i < m,
        flew(h, a.take(i), k, pn),
{
    let b = a.take(m);
    assert(judged(h, b, a[m])) by {
        reveal(all_judged);
    }
    let i = if is_acked(b, k, pn) {
        choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)
    } else {
        choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)
    };
    assert(a[i] == b[i]);
    assert(judged(h, a.take(i), a[i])) by {
        reveal(all_judged);
    }
    i
}

/// A packet that had left before the first `i` of acts whose packets are apart, its space kept, is one to take.
#[verifier::spinoff_prover]
proof fn lemma_flew_to_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, i: int, k: PacketKind, pn: u64)
    requires
        0 <= i <= b.len(),
        flew(h, b.take(i), k, pn),
        !is_counted(b, k, pn),
        is_acked(b, k, pn) || is_lost(b, k, pn),
        apart_all(pkts(h, b)),
        !discarded(h, cfg, l, b, k),
    ensures
        to_count(h, cfg, l, b, k, pn),
{
    hide(discarded);
    let c = b.take(i);
    let f = choose|f: int| 0 <= f < crate::recs::flights(h, c).len() && (#[trigger] crate::recs::flights(h, c)[f]).p.kind == k
        && crate::recs::flights(h, c)[f].p.pn == pn && quic::api_spec::ld_sent::elic(crate::recs::flights(h, c)[f].p);
    let x = lemma_flown_pkt(h, c, f);
    assert(c + b.skip(i) =~= b);
    lemma_pkts_cat(h, c, b.skip(i));
    assert(pkts(h, b)[x] == pkts(h, c)[x]) by {
        assert(pkts(h, b).take(pkts(h, c).len() as int)[x] == pkts(h, b)[x]);
    }
    crate::settling::lemma_found(pkts(h, b), x);
    reveal(to_count);
}

#[verifier::spinoff_prover]
proof fn lemma_taken_flown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, k: PacketKind, pn: u64)
    requires
        0 <= m < a.len(),
        a[m] matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn,
        all_judged(h, a),
        apart_all(pkts(h, a.take(m))),
        !discarded(h, cfg, l, a.take(m), k),
    ensures
        to_count(h, cfg, l, a.take(m), k, pn),
{
    hide(discarded);
    let b = a.take(m);
    assert(judged(h, b, a[m])) by {
        reveal(all_judged);
    }
    let i = lemma_counted_flew(h, a, m, k, pn);
    assert(b.take(i) =~= a.take(i));
    lemma_flew_to_count(h, cfg, l, b, i, k, pn);
}

/// Every `Counted` act of `a` takes a packet that the controller had yet to take.
pub open spec fn all_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Counted { k, pn, .. } ==> to_count(h, cfg, l, a.take(i), k, pn))
}

/// The packets of the first acts are apart if all are.
#[verifier::spinoff_prover]
pub proof fn lemma_apart_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        apart_all(pkts(h, b)),
    ensures
        apart_all(pkts(h, a)),
{
    assert(a + b.skip(a.len() as int) =~= b);
    lemma_pkts_cat(h, a, b.skip(a.len() as int));
    let (xs, ys) = (pkts(h, a), pkts(h, b));
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn) by {
        assert(ys.take(xs.len() as int)[i] == ys[i] && ys.take(xs.len() as int)[j] == ys[j]);
    }
}

/// So of acts that are judged, whose packets are apart.
#[verifier::spinoff_prover]
proof fn lemma_all_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        counted_held(h, cfg, l, a),
        all_judged(h, a),
        apart_all(pkts(h, a)),
    ensures
        all_taken(h, cfg, l, a),
{
    hide(discarded);
    hide(pkts);
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Counted { k, pn, .. } ==> to_count(h, cfg, l, a.take(i), k, pn)) by {
        if let Act::Counted { k, pn, .. } = a[i] {
            assert(!discarded(h, cfg, l, a.take(i), k)) by {
                reveal(counted_held);
            }
            lemma_apart_prefix(h, a.take(i), a);
            lemma_taken_flown(h, cfg, l, a, i, k, pn);
        }
    }
}

/// At a view: the controller takes no packet of a space that the acts of life `j` so far discarded, and each act of them is judged.
#[verifier::spinoff_prover]
pub proof fn lemma_view_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, k).0, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        counted_held(h, cfg, ls[j], whole_of(run, units, k)[j]),
        all_judged(h, whole_of(run, units, k)[j]),
{
    hide(server_ok_run);
    lemma_counted_upto(h, cfg, ls, run, units, k);
    lemma_judged_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(whole_of(run, units, k).len() == led_of(run, units, k).0.ls.len()) by {
        reveal(wholes);
    }
    let a = whole_of(run, units, k)[j];
    assert(all_judged(h, a)) by {
        reveal(judged_at);
    }
    lemma_counted_of(h, cfg, ls, whole_of(run, units, k), j);
}

/// The controller takes only what it may, in the whole lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        crate::paths_home::counts_right(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_view_held(h, cfg, run, units, ms, n, j);
    lemma_woven_right(h, cfg, ms, j);
}

/// Of a woven life whose acts the controller is held by and are judged.
#[verifier::spinoff_prover]
proof fn lemma_woven_right(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>, j: int)
    requires
        accounts_woven(h, cfg, ms),
        0 <= j < ms.len(),
        counted_held(h, cfg, ms[j], ms[j].acts),
        all_judged(h, ms[j].acts),
    ensures
        crate::paths_home::counts_right(h, cfg, ms[j]),
{
    assert(numbers_rise(h, ms[j])) by {
        reveal(accounts_woven);
    }
    lemma_life_right(h, cfg, ms[j]);
}

#[verifier::spinoff_prover]
proof fn lemma_life_right(h: Seq<Ev>, cfg: SpecConfig, m: Life)
    requires
        numbers_rise(h, m),
        counted_held(h, cfg, m, m.acts),
        all_judged(h, m.acts),
    ensures
        crate::paths_home::counts_right(h, cfg, m),
{
    crate::home_full::lemma_rise_apart(h, m);
    lemma_all_taken(h, cfg, m, m.acts);
    reveal(crate::paths_home::counts_right);
}

} // verus!
