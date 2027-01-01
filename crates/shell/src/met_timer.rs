//! `met_paths::met_told` over a timer's step of the table (row mm-rec-paths): it sends and answers nothing, gives a challenge up
//! or starts one over none that is timed (`path_heard::timer_free`), and says nothing new of a path's size.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::master::*;
use crate::met_paths::{asked_pairs, met_told, one_an_act};
use crate::met_steps::{answers_new_told, lemma_asked_split, lemma_met_step};
use crate::theorem::*;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{paths_step, tr, tr_grew, PathWhy};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::started_free;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_run};
use quic::path::{Paths, SpecPath};

verus! {

/// One path, whose history gained only what a timer adds.
proof fn lemma_met_timed(h: Seq<Ev>, a: Seq<Act>, y: SpecPath, y2: SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        no_drop(a),
        tr_grew(y.amp_trace, y2.amp_trace),
        run_may(y2.amp_trace),
        started_free(y.amp_trace, y2.amp_trace),
        forall|e: int| y.amp_trace.len() <= e < y2.amp_trace.len() ==> (#[trigger] y2.amp_trace[e]) is Started || y2.amp_trace[e] is Expired,
    ensures
        met_told(h, a, y2, x),
{
    let (t, t2) = (y.amp_trace, y2.amp_trace);
    lemma_asked_split(t, t2);
    lemma_timed_quiet(t, t2, t2.len() as int);
    assert(t2.take(t2.len() as int) =~= t2);
    assert(asked_pairs(t2.skip(t.len() as int)) =~= Seq::empty());
    assert(asks_sent_to(h, a, x) =~= asks_sent_to(h, a, x) + asked_pairs(t2.skip(t.len() as int)));
    assert(a.is_prefix_of(a)) by {
        assert(a.take(a.len() as int) =~= a);
    }
    assert(one_an_act(h, a, x)) by {
        reveal(met_told);
    }
    assert(val_run(t).mtu_ok ==> carried_full(h, a, x)) by {
        reveal(met_told);
    }
    assert(answers_new_told(h, a, t, t2, x));
    lemma_met_step(h, a, a, y, y2, x);
}

/// What a timer adds sends no challenge, takes no answer and says nothing of the size.
proof fn lemma_timed_quiet(t: Seq<AmpEv>, t2: Seq<AmpEv>, n: int)
    requires
        tr_grew(t, t2),
        t.len() <= n <= t2.len(),
        forall|e: int| t.len() <= e < t2.len() ==> (#[trigger] t2[e]) is Started || t2[e] is Expired,
    ensures
        asked_pairs(t2.take(n)) == asked_pairs(t),
        val_run(t2.take(n)).mtu_ok ==> val_run(t).mtu_ok,
    decreases n,
{
    if n == t.len() {
        assert(t2.take(n) =~= t);
    } else {
        lemma_timed_quiet(t, t2, n - 1);
        let u = t2.take(n);
        assert(u.drop_last() =~= t2.take(n - 1));
        assert(u.last() == t2[n - 1]);
        assert(t2[n - 1] is Started || t2[n - 1] is Expired);
        reveal_with_fuel(asked_pairs, 2);
    }
}

/// ... so each path of a table keeps it over the timer's step.
pub proof fn lemma_met_timer(h: Seq<Ev>, a: Seq<Act>, p: Paths, p2: Paths, q: PathId, x: Addr, pto_us: u64, now: u64, rand: Seq<u8>)
    requires
        met_told(h, a, p.path(q), x),
        no_drop(a),
        paths_step(p, p2, PathWhy::Timer(pto_us), now, rand),
        p.wf(),
        p2.wf(),
        p.has(q),
        p2.has(q),
    ensures
        met_told(h, a, p2.path(q), x),
{
    p.lemma_wf();
    p2.lemma_wf();
    assert(p.ever(q) && p2.ever(q));
    assert(tr(p, q) == p.path(q).amp_trace && tr(p2, q) == p2.path(q).amp_trace);
    assert(run_may(p2.path(q).amp_trace)) by {
        assert(quic::path::path_ok(p2.path(q)));
        reveal(quic::api_spec::path_run::path_ran);
    }
    let (t, t2) = (tr(p, q), tr(p2, q));
    assert(tr_grew(t, t2) && started_free(t, t2) && forall|e: int| t.len() <= e < t2.len() ==> (#[trigger] t2[e]) is Started || t2[e] is Expired) by {
        reveal(paths_step);
        assert(tr_grew(tr(p, q), tr(p2, q)));
        assert(started_free(tr(p, q), tr(p2, q)));
        assert forall|e: int| t.len() <= e < t2.len() implies (#[trigger] t2[e]) is Started || t2[e] is Expired by {
            assert(quic::api_spec::path_heard::why_ok(PathWhy::Timer(pto_us), tr(p2, q)[e], now, rand));
        }
    }
    lemma_met_timed(h, a, p.path(q), p2.path(q), x);
}

} // verus!
