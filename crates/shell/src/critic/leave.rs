//! RFC 9114 §5.2 (`master::stop_told`, `master::stop_ends`): the servers that the two refuse, and what `stop_ends` comes to
//! by a clock that goes on.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;

verus! {

/// The breach: at a wait long after the request, a connection open then owes the news. Such a server was asked to stop, served
/// on and told nobody.
pub proof fn lemma_untold_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        0 <= at < h.len() && (h[at] matches Ev::Clock { slept: Some(_), .. }),
        reads_after_stop(h.take(at), 0) > stop_turns(),
        until_tick(l, at) == Some(a) && open_then(h, cfg, l, a, at),
        !ending(h.take(at), cfg, l, a) && !no_path(h.take(at), cfg, l, a) && !lapsed(h.take(at), cfg, l, a),
        hs_complete(h.take(at), cfg, l, a) && !last_used(a),
        !goaway_written(l),
    ensures
        !stop_told(h, cfg, l),
{
    hide(tls);
    reveal(stop_told);
    assert(leave_owed(h.take(at), cfg, l, a));
}

/// ... and one that wrote it and keeps a byte that nothing holds back.
pub proof fn lemma_kept_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, o: nat)
    requires
        0 <= at < h.len() && (h[at] matches Ev::Clock { slept: Some(_), .. }),
        reads_after_stop(h.take(at), 0) > stop_turns(),
        until_tick(l, at) == Some(a) && open_then(h, cfg, l, a, at),
        !ending(h.take(at), cfg, l, a) && !no_path(h.take(at), cfg, l, a) && !lapsed(h.take(at), cfg, l, a),
        hs_complete(h.take(at), cfg, l, a) && !last_used(a),
        goaway_due(h.take(at), cfg, l, a, o),
    ensures
        !stop_told(h, cfg, l),
{
    hide(tls);
    hide(goaway_due);
    reveal(stop_told);
    assert(leave_owed(h.take(at), cfg, l, a));
}

/// The breach of the other clause: the clock is read once too often, long after the request. Such a server does not stop.
pub proof fn lemma_serves_on_rejects(h: Seq<Ev>)
    requires
        reads_after_stop(h, drain_most()) > end_turns(),
    ensures
        !stop_ends(h),
{
}

/// By a clock that goes on, at most `after` reads fall in the first `after` µs.
proof fn lemma_early_reads(h: Seq<Ev>, after: nat)
    requires
        clock_goes_on(h),
    ensures
        asked_at(h) is None ==> reads_after_stop(h, 0) == 0 && reads_after_stop(h, after) == 0,
        asked_at(h) matches Some(t) ==> {
            &&& t <= clock_at_end(h)
            &&& reads_after_stop(h, 0) - reads_after_stop(h, after) <= after
            &&& reads_after_stop(h, 0) - reads_after_stop(h, after) <= clock_at_end(h) - t
        },
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        assert forall|i: int| 0 <= i < p.len() && ((#[trigger] p[i]) matches Ev::Clock { .. }) && asked_at(p.take(i)) is Some implies p[i]->Clock_now
            > clock_at_end(p.take(i)) by {
            assert(p.take(i) =~= h.take(i));
            assert(h[i] == p[i]);
        }
        lemma_early_reads(p, after);
        let n = h.len() - 1;
        assert(h.take(n) =~= p);
        if h[n] is Clock {
            assert(asked_at(p) is Some ==> h[n]->Clock_now > clock_at_end(p));
        }
    }
}

/// So by the count of all reads: a clock that goes on and more reads than the time and the turns after it hold are refused too.
pub proof fn lemma_reads_past_the_stop_rejects(h: Seq<Ev>)
    requires
        clock_goes_on(h),
        reads_after_stop(h, 0) > drain_most() + end_turns(),
    ensures
        !stop_ends(h),
{
    lemma_early_reads(h, drain_most());
}

} // verus!
