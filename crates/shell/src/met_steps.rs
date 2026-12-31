//! `met_paths::met_told` over a step (row mm-rec-paths): the acts and a path's history both go on. What each kind of unit has
//! to show of the new events alone is what these lemmas ask.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::met_paths::{answers_told, asked_pairs, met_told, one_an_act};
use crate::theorem::{Addr, Ev};
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::none_replaced;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr_grew;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_run};
use quic::path::SpecPath;

verus! {

/// The events of `t2` past `t` started no validation over a timed challenge.
pub open spec fn started_free(t: Seq<AmpEv>, t2: Seq<AmpEv>) -> bool {
    forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Started ==> val_run(t2.take(e)).owed || val_run(t2.take(e)).challenge is None
}

/// Each answer of `t2` past `t` is one an act of `b` counts, after as many sends to `x` as the history had then.
pub open spec fn answers_new_told(h: Seq<Ev>, b: Seq<Act>, t: Seq<AmpEv>, t2: Seq<AmpEv>, x: Addr) -> bool {
    forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Answered ==> exists|z: int| #[trigger] counted_here(h, b, z, x, t2[e]->Answered_0@)
        && asks_sent_to(h, b.take(z), x).len() >= asked_pairs(t2.take(e)).len()
}

/// The sends of a history that goes on are its front's and then the new ones.
pub proof fn lemma_asked_split(t: Seq<AmpEv>, t2: Seq<AmpEv>)
    requires
        tr_grew(t, t2),
    ensures
        asked_pairs(t2) == asked_pairs(t) + asked_pairs(t2.skip(t.len() as int)),
    decreases t2.len(),
{
    let n = t.len() as int;
    if t2.len() == n {
        assert(t2 =~= t);
        assert(t2.skip(n) =~= Seq::<AmpEv>::empty());
        assert(asked_pairs(t) + asked_pairs(Seq::<AmpEv>::empty()) =~= asked_pairs(t));
    } else {
        let d = t2.drop_last();
        assert(tr_grew(t, d)) by {
            assert(d.take(n) =~= t2.take(n));
        }
        lemma_asked_split(t, d);
        assert(t2.skip(n).drop_last() =~= d.skip(n));
        assert(t2.skip(n).last() == t2.last());
        assert(asked_pairs(t2) =~= asked_pairs(t) + asked_pairs(t2.skip(n)));
    }
}

/// The acts that go on have the sends of their front first.
pub proof fn lemma_sends_prefix(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
    ensures
        asks_sent_to(h, a, x).is_prefix_of(asks_sent_to(h, b, x)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_sends_prefix(h, a, c, x);
    }
}

/// What the path had of the answers, it has of the longer acts.
proof fn lemma_answers_kept(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, t: Seq<AmpEv>, t2: Seq<AmpEv>, x: Addr)
    requires
        a.is_prefix_of(b),
        tr_grew(t, t2),
        answers_told(h, a, t, x),
        answers_new_told(h, b, t, t2, x),
    ensures
        answers_told(h, b, t2, x),
{
    assert forall|e: int| 0 <= e < t2.len() && (#[trigger] t2[e]) is Answered implies exists|z: int| #[trigger] counted_here(h, b, z, x,
        t2[e]->Answered_0@) && asks_sent_to(h, b.take(z), x).len() >= asked_pairs(t2.take(e)).len() by {
        if e < t.len() {
            assert(t2.take(t.len() as int)[e] == t2[e]);
            assert(t[e] == t2[e] && t.take(e) =~= t2.take(e)) by {
                assert(t2.take(t.len() as int).take(e) =~= t2.take(e));
            }
            let d = t[e]->Answered_0@;
            let z = choose|z: int| #[trigger] counted_here(h, a, z, x, d) && asks_sent_to(h, a.take(z), x).len() >= asked_pairs(t.take(e)).len();
            assert(b.take(z) =~= a.take(z)) by {
                assert(b.take(a.len() as int).take(z) =~= b.take(z));
            }
            assert(b[z] == a[z]) by {
                assert(b.take(a.len() as int)[z] == b[z]);
            }
            assert(counted_here(h, b, z, x, d));
        }
    }
}

/// A step: the sends to `x` are those the history gained, the answers it gained are counted, no timed challenge was replaced,
/// and 1200 bytes that the path came to carry the acts have it carry.
pub proof fn lemma_met_step(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, y: SpecPath, y2: SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        a.is_prefix_of(b),
        tr_grew(y.amp_trace, y2.amp_trace),
        run_may(y2.amp_trace),
        started_free(y.amp_trace, y2.amp_trace),
        asks_sent_to(h, b, x) == asks_sent_to(h, a, x) + asked_pairs(y2.amp_trace.skip(y.amp_trace.len() as int)),
        one_an_act(h, b, x),
        answers_new_told(h, b, y.amp_trace, y2.amp_trace, x),
        val_run(y2.amp_trace).mtu_ok ==> carried_full(h, b, x),
    ensures
        met_told(h, b, y2, x),
{
    reveal(met_told);
    let (t, t2) = (y.amp_trace, y2.amp_trace);
    lemma_asked_split(t, t2);
    lemma_answers_kept(h, a, b, t, t2, x);
    assert(none_replaced(t2)) by {
        assert forall|e: int| 0 <= e < t2.len() && (#[trigger] t2[e]) is Started implies val_run(t2.take(e)).owed || val_run(t2.take(e)).challenge is None by {
            if e < t.len() {
                assert(t2.take(t.len() as int)[e] == t2[e]);
                assert(t[e] == t2[e] && t.take(e) =~= t2.take(e)) by {
                    assert(t2.take(t.len() as int).take(e) =~= t2.take(e));
                }
            }
        }
    }
}

/// An act that sends nothing keeps `one_an_act`, and one that sends `x` at most one challenge does.
pub proof fn lemma_one_push(h: Seq<Ev>, a: Seq<Act>, e: Act, x: Addr)
    requires
        one_an_act(h, a, x),
        asks_sent_to(h, a.push(e), x).len() <= asks_sent_to(h, a, x).len() + 1,
    ensures
        one_an_act(h, a.push(e), x),
{
    let b = a.push(e);
    assert forall|n: int| 0 <= n < b.len() implies #[trigger] asks_sent_to(h, b.take(n + 1), x).len() <= asks_sent_to(h, b.take(n), x).len() + 1 by {
        if n < a.len() {
            assert(b.take(n + 1) =~= a.take(n + 1) && b.take(n) =~= a.take(n));
        } else {
            assert(b.take(n + 1) =~= b && b.take(n) =~= a);
        }
    }
}

} // verus!
