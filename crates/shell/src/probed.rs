//! Probes owed (RFC 9002 §6.2.4; master clause A5's `Duty::Probe`): a space whose probe timeout expired and from which no ack-eliciting
//! packet left since (`master::owes_probe`) still owes a probe in its connection's loss recovery, or was given up. Here over the acts and
//! steps of one unit, woven; `home_probe.rs` has the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::rfc_pto_time_and_space;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_sents_grow, lemma_sents_take};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::unfired;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step, sents as sents_of};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, flying};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;

verus! {

/// Each space that owes a probe by the acts `a` owes one in the recovery state `s`, or was given up.
pub open spec fn probes_told(a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind| #[trigger] owes_probe(a, k) ==> given_up(s, k) || s.v.probes_owed[sp(k)] > 0
}

/// No packet in flight was sent among the steps of `r` from the `i`th on.
#[verifier::opaque]
pub open spec fn no_sends(r: LdRun, i: int) -> bool {
    forall|v: int| i <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sent)
}

/// `a` owes what `b` does.
pub open spec fn same_owed(a: Seq<Act>, b: Seq<Act>) -> bool {
    forall|k: PacketKind| #[trigger] owes_probe(b, k) == owes_probe(a, k)
}

// =====================================================================================================================
// One step
// =====================================================================================================================

/// Acts that are recovery's but no PTO change nothing.
proof fn lemma_owed_cat(a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|x: int| 0 <= x < ys.len() ==> is_rec(#[trigger] ys[x]) && !(ys[x] is Pto),
    ensures
        same_owed(a, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert(is_rec(ys[ys.len() - 1]) && !(ys[ys.len() - 1] is Pto));
        assert forall|x: int| 0 <= x < zs.len() implies is_rec(#[trigger] zs[x]) && !(zs[x] is Pto) by {
            assert(zs[x] == ys[x]);
        }
        lemma_owed_cat(a, zs);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
        assert forall|k: PacketKind| #[trigger] owes_probe(a + ys, k) == owes_probe(a, k) by {
            assert(owes_probe(a + zs, k) == owes_probe(a, k));
        }
    }
}

proof fn lemma_persist_kinds(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|x: int| 0 <= x < persist_acts(v, b, mad, addrs, n).len() ==> #[trigger] persist_acts(v, b, mad, addrs, n)[x] is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persist_kinds(v, b, mad, addrs, n - 1);
        let (xs, ys) = (persist_acts(v, b, mad, addrs, n - 1), persist_acts(v, b, mad, addrs, n));
        assert forall|x: int| 0 <= x < ys.len() implies #[trigger] ys[x] is Persist by {
            if x < xs.len() {
                assert(ys[x] == xs[x]);
            }
        }
    }
}

/// The acts of a step that lets no PTO expire.
proof fn lemma_step_kinds(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        !(act is Pto),
    ensures
        forall|x: int| 0 <= x < step_acts(a, act, b, addrs).len() ==> is_rec(#[trigger] step_acts(a, act, b, addrs)[x]) && !(step_acts(a, act, b, addrs)[x] is Pto),
{
    if let LdAct::Pump { mad, .. } = act {
        if a.v.backlog.len() > 0 {
            let c = a.v.backlog[0];
            lemma_persist_kinds(b.v, c, mad, addrs, c.records.len() as int);
        }
    }
}

/// A step that sends nothing clears no probe but of a space it gives up.
proof fn lemma_owed_kept(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.v.space_gen.len() == 3,
        a.v.probes_owed.len() == 3,
        given_up(a, k) || a.v.probes_owed[sp(k)] > 0,
        act matches LdAct::Sent { k: j, .. } ==> j != k,
    ensures
        given_up(b, k) || b.v.probes_owed[sp(k)] > 0,
{
}

/// A PTO makes the space it was of owe a probe.
proof fn lemma_owed_fired(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        a.v.space_gen.len() == 3,
        act matches LdAct::Pto { e, .. } && (rfc_pto_time_and_space(a.v, e) matches Some(x) && x.1 == k),
    ensures
        given_up(b, k) || b.v.probes_owed[sp(k)] > 0,
{
}

#[verifier::spinoff_prover]
proof fn lemma_probe_step(xs: Seq<Act>, a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        ld_step(a, act, b),
        a.v.space_gen.len() == 3,
        a.v.probes_owed.len() == 3,
        probes_told(xs, a),
        act matches LdAct::Sent { k, .. } ==> !owes_probe(xs, k),
    ensures
        probes_told(xs + step_acts(a, act, b, addrs), b),
        !(act is Pto) ==> same_owed(xs, xs + step_acts(a, act, b, addrs)),
{
    hide(ld_step);
    let ys = step_acts(a, act, b, addrs);
    if let LdAct::Pto { e, .. } = act {
        assert(rfc_pto_time_and_space(a.v, e) is Some) by {
            reveal(ld_step);
        }
        let j = rfc_pto_time_and_space(a.v, e)->Some_0.1;
        assert(ys =~= seq![Act::Pto { k: j }]);
        assert((xs + ys).drop_last() =~= xs && (xs + ys).last() == Act::Pto { k: j });
        assert forall|k: PacketKind| #[trigger] owes_probe(xs + ys, k) implies given_up(b, k) || b.v.probes_owed[sp(k)] > 0 by {
            if j == k {
                lemma_owed_fired(a, act, b, k);
            } else {
                assert(owes_probe(xs, k));
                lemma_owed_kept(a, act, b, k);
            }
        }
    } else {
        lemma_step_kinds(a, act, b, addrs);
        lemma_owed_cat(xs, ys);
        assert forall|k: PacketKind| #[trigger] owes_probe(xs + ys, k) implies given_up(b, k) || b.v.probes_owed[sp(k)] > 0 by {
            assert(owes_probe(xs, k));
            lemma_owed_kept(a, act, b, k);
        }
    }
}

// =====================================================================================================================
// A stretch of steps
// =====================================================================================================================

/// Steps `i` to `j` after the acts `a`: each packet they sent is of a space that owes no probe by `a`.
#[verifier::spinoff_prover]
proof fn lemma_probe_range(a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= i <= j <= r.steps.len(),
        unfired(r, o) || no_sends(r, o),
        probes_told(a, r.at(i)),
        forall|v: int, k: PacketKind| i <= v < j && #[trigger] sent_of(r, v, k) ==> !owes_probe(a, k),
    ensures
        probes_told(a + run_acts(r, addrs, i, j), r.at(j)),
        unfired(r, o) ==> same_owed(a, a + run_acts(r, addrs, i, j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, addrs, i, j) =~= a);
    } else {
        let m = j - 1;
        lemma_probe_range(a, r, addrs, o, i, m);
        let (b, act) = (a + run_acts(r, addrs, i, m), r.steps[m].act);
        quic::api_spec::ld_last::lemma_sized(r, m);
        quic::api_spec::ld_thm::lemma_at(r, m);
        quic::api_spec::ld_fate::lemma_fit(r, m);
        if let LdAct::Sent { k, .. } = act {
            assert(sent_of(r, m, k));
            assert(unfired(r, o)) by {
                reveal(no_sends);
            }
            assert(owes_probe(b, k) == owes_probe(a, k));
        }
        assert(unfired(r, o) ==> !(act is Pto)) by {
            reveal(unfired);
        }
        lemma_probe_step(b, r.at(m), act, r.at(j), addrs);
        assert(a + run_acts(r, addrs, i, j) =~= b + step_acts(r.at(m), act, r.steps[m].to, addrs));
        if unfired(r, o) {
            assert forall|k: PacketKind| #[trigger] owes_probe(a + run_acts(r, addrs, i, j), k) == owes_probe(a, k) by {
                assert(owes_probe(b, k) == owes_probe(a, k));
            }
        }
    }
}

/// Step `v` sent a packet in flight of `k`.
pub open spec fn sent_of(r: LdRun, v: int, k: PacketKind) -> bool {
    r.steps[v].act matches LdAct::Sent { k: j, .. } && j == k
}

// =====================================================================================================================
// Which packet a step sent
// =====================================================================================================================

/// A packet sent is before the `c`th mark just when fewer than `c` were since step `i`.
proof fn lemma_nth_count(s: Seq<LdStep>, i: int, c: nat, v: int)
    requires
        0 <= i <= v < s.len(),
        s[v].act is Sent,
    ensures
        v < nth_mark(s, true, i, c) <==> sents_of(s.take(v)).len() < sents_of(s.take(i)).len() + c,
    decreases s.len() - i,
{
    lemma_sents_take(s, i);
    lemma_nth_in(s, true, i, c);
    lemma_sents_grow(s, i, v);
    if i < v {
        if !marks(s[i].act, true) {
            lemma_nth_count(s, i + 1, c, v);
        } else if c > 0 {
            lemma_nth_count(s, i + 1, (c - 1) as nat, v);
        } else {
            lemma_sents_grow(s, i + 1, v);
        }
    } else if c > 0 {
        lemma_nth_in(s, true, i + 1, (c - 1) as nat);
    }
}

proof fn lemma_flying_from(ps: Seq<SpecOutPacket>, n: int) -> (i: int)
    requires
        0 <= n < flying(ps).len(),
    ensures
        0 <= i < ps.len(),
        ps[i] == flying(ps)[n],
    decreases ps.len(),
{
    let qs = ps.drop_last();
    if n < flying(qs).len() {
        lemma_flying_from(qs, n)
    } else {
        ps.len() - 1
    }
}

/// `b` has all that left before step `o`, and no more.
pub open spec fn even_at(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>) -> bool {
    sents_of(r.steps.take(o)).len() == flights(h, b).len()
}

/// The step that sent a packet of `k` belongs to the act that did.
#[verifier::spinoff_prover]
proof fn lemma_sent_act(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, v: int, k: PacketKind)
    requires
        starts_at(h, r, true, o, b, xs, m),
        even_at(h, r, o, b),
        0 < n <= xs.len(),
        stop(r, true, o, xs, n - 1) <= v < stop(r, true, o, xs, n),
        sent_of(r, v, k),
    ensures
        xs[n - 1] matches Act::Sent { ps, .. } && exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames),
{
    let s = r.steps;
    lemma_far(h, r, true, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n - 1);
    lemma_nth_count(s, o, marks_in(xs, true, n - 1), v);
    lemma_nth_count(s, o, marks_in(xs, true, n), v);
    lemma_sents_take(s, v);
    lemma_sents_grow(s, v + 1, s.len() as int);
    assert(s.take(s.len() as int) =~= s);
    let t = sents_of(s.take(v)).len() as int;
    assert(sents_of(s)[t].0 == k) by {
        assert(sents_of(s).take(t + 1)[t] == sents_of(s.take(v + 1))[t]);
    }
    lemma_flights_marks(h, xs, n - 1);
    lemma_flights_marks(h, xs, n);
    let x = xs[n - 1];
    let u = t - flights(h, b).len() - flights(h, xs.take(n - 1)).len();
    let f = (flights(h, b) + flights(h, xs))[t];
    assert(xs.take(n - 1 + 1) == xs.take(n));
    assert(f == flights(h, seq![x])[u]) by {
        let g = flights(h, xs.take(n));
        assert(flights(h, xs).take(g.len() as int) =~= g);
        assert(flights(h, xs)[t - flights(h, b).len()] == g[t - flights(h, b).len()]);
    }
    assert(recorded(sents_of(s)[t], f, m)) by {
        reveal(starts_at);
        reveal(tied);
    }
    assert(f.p.kind == k && elic(f.p));
    assert(seq![x].drop_last() =~= Seq::<Act>::empty());
    reveal_with_fuel(flights, 2);
    if let Act::Sent { at, ps, .. } = x {
        assert(flights(h, seq![x]) =~= flown(h[at], ps));
        let i = lemma_flying_from(ps, u);
        assert(ps[i] == f.p);
    }
}

/// No step past the last act sent any.
proof fn lemma_sent_done(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, v: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even_at(h, r, o, b),
        o <= v < r.steps.len(),
        !tx || stop(r, tx, o, xs, xs.len() as int) <= v,
    ensures
        !(r.steps[v].act is Sent),
{
    let s = r.steps;
    if s[v].act is Sent {
        let n = xs.len() as int;
        assert(xs.take(n) =~= xs);
        assert(s.take(s.len() as int) =~= s);
        lemma_flights_marks(h, xs, n);
        lemma_far(h, r, tx, o, b, xs, m, n);
        reveal(starts_at);
        lemma_sents_take(s, v);
        lemma_sents_grow(s, v + 1, s.len() as int);
        lemma_sents_grow(s, o, v);
        if tx {
            lemma_nth_count(s, o, marks_in(xs, true, n), v);
        }
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

proof fn lemma_probe_put(a: Seq<Act>, x: Act, s: LdState)
    requires
        probes_told(a, s),
    ensures
        probes_told(put(a, x), s),
        x matches Act::Sent { ps, .. } ==> forall|k: PacketKind|
            (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames)) ==> !#[trigger] owes_probe(put(a, x), k),
{
    if !is_rec(x) {
        let b = put(a, x);
        assert(b.drop_last() =~= a && b.last() == moved(a, x));
        assert forall|k: PacketKind| #[trigger] owes_probe(b, k) implies owes_probe(a, k) by {}
    }
}

proof fn lemma_probe_join(a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= i <= j <= r.steps.len(),
        unfired(r, o) || no_sends(r, o),
        probes_told(a, r.at(i)),
        forall|v: int, k: PacketKind| i <= v < j && #[trigger] sent_of(r, v, k) ==> !owes_probe(a, k),
    ensures
        probes_told(join(a, run_acts(r, addrs, i, j)), r.at(j)),
{
    if a.len() > 0 {
        lemma_probe_range(a, r, addrs, o, i, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_probe_weave(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even_at(h, r, o, b),
        unfired(r, o) || no_sends(r, o),
        probes_told(b, r.at(o)),
        0 <= n <= xs.len(),
    ensures
        probes_told(weave(r, addrs, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n))),
    decreases n,
{
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    if n == 0 {
        assert forall|v: int, k: PacketKind| o <= v < j && #[trigger] sent_of(r, v, k) implies !owes_probe(b, k) by {
            if tx {
                lemma_nth_count(r.steps, o, 0, v);
                lemma_sents_grow(r.steps, o, v);
            } else {
                lemma_sent_done(h, r, tx, o, b, xs, m, v);
            }
        }
        lemma_probe_join(b, r, addrs, o, o, j);
    } else {
        let i = stop(r, tx, o, xs, n - 1);
        let (a, x) = (weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_probe_weave(h, r, addrs, tx, o, b, xs, m, n - 1);
        lemma_probe_put(a, x, r.at(i));
        assert forall|v: int, k: PacketKind| i <= v < j && #[trigger] sent_of(r, v, k) implies !owes_probe(put(a, x), k) by {
            if tx {
                lemma_sent_act(h, r, o, b, xs, m, n, v, k);
            } else {
                lemma_sent_done(h, r, tx, o, b, xs, m, v);
            }
        }
        lemma_probe_join(put(a, x), r, addrs, o, i, j);
    }
}

/// Over a unit's acts, woven with its steps.
#[verifier::spinoff_prover]
pub proof fn lemma_probe_woven(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even_at(h, r, o, b),
        unfired(r, o) || no_sends(r, o),
        probes_told(b, r.at(o)),
    ensures
        probes_told(woven(r, m, tx, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    let i = stop(r, tx, o, xs, n);
    lemma_probe_weave(h, r, m, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let a = weave(r, m, tx, o, b, xs, n);
    assert forall|v: int, k: PacketKind| i <= v < r.steps.len() && #[trigger] sent_of(r, v, k) implies !owes_probe(a, k) by {
        lemma_sent_done(h, r, tx, o, b, xs, m, v);
    }
    lemma_probe_join(a, r, m, o, i, r.steps.len() as int);
}

/// A unit that is no send sent nothing.
pub proof fn lemma_no_sends(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, false, o, b, xs, m),
        even_at(h, r, o, b),
    ensures
        no_sends(r, o),
{
    reveal(no_sends);
    assert forall|v: int| o <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Sent) by {
        lemma_sent_done(h, r, false, o, b, xs, m, v);
    }
}

} // verus!
