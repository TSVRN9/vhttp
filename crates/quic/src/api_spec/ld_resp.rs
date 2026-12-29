//! What one PATH_RESPONSE makes of the path table and of loss recovery together (RFC 9000 §8.2.3, §9.4), and the frames of a
//! packet one by one with the path table between each two (row mm-rec-paths).
use super::ld_heard::did_one;
use super::ld_run::{LdAct, LdRun};
use super::evict::path_slot;
use crate::amp::{lemma_valid_grew, validated_in};
use crate::conn::paths_idle;
use crate::datagram::PathId;
use crate::path::{response_taken, PathState, Paths};
use vstd::prelude::*;

verus! {

/// Path `q` of the table `a` is validated in `b` and was not in `a`.
pub open spec fn newly(a: Paths, b: Paths, q: PathId) -> bool {
    a.has(q) && !(a.state_spec(q) is Validated) && b.state_spec(q) is Validated
}

/// The frame validated `q` and no other path, and recovery started `q`'s slot again, whose epoch can still grow.
pub open spec fn resp_reset(o: LdRun, n: LdRun, a: Paths, b: Paths, q: PathId) -> bool {
    &&& newly(a, b, q)
    &&& forall|q2: PathId| #[trigger] newly(a, b, q2) ==> q2 == q
    &&& did_one(o, n, LdAct::Reset { q: path_slot(q) })
    &&& o.now_state().v.cc.contains_key(path_slot(q))
    &&& o.now_state().v.cc[path_slot(q)].epoch < u32::MAX
}

/// A PATH_RESPONSE with the data `y`: it takes the paths from `a` to `b` and recovery's history from `o` to `n`. It validates what
/// held the challenge (`response_taken`), takes no challenge that was not held (`paths_idle`), and either validates no path and
/// leaves recovery, or does `Reset` for the one it validated.
pub open spec fn resp_step(o: LdRun, n: LdRun, a: Paths, b: Paths, y: Seq<u8>) -> bool {
    &&& response_taken(a, b, y)
    &&& paths_idle(a, b)
    &&& forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated
    &&& {
        ||| n == o && forall|q: PathId| !#[trigger] newly(a, b, q)
        ||| exists|q: PathId| #[trigger] resp_reset(o, n, a, b, q)
    }
}

/// A validated path stays so while each path's history only goes on.
pub proof fn lemma_stays_validated(a: Paths, b: Paths)
    requires
        a.wf(),
        b.wf(),
        forall|q: PathId| #[trigger] b.ever(q) == a.ever(q),
        forall|q: PathId| super::path_heard::tr_grew(super::path_heard::tr(a, q), #[trigger] super::path_heard::tr(b, q)),
        b.ids() == a.ids(),
    ensures
        forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated,
{
    a.lemma_wf();
    b.lemma_wf();
    assert forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated implies b.state_spec(q) is Validated by {
        assert(b.has(q));
        assert(a.ever(q) && b.ever(q));
        assert(crate::path::path_ok(a.path(q)) && crate::path::path_ok(b.path(q)));
        let (x, y) = (super::path_heard::tr(a, q), super::path_heard::tr(b, q));
        assert(super::path_heard::tr_grew(x, y));
        assert(validated_in(x));
        lemma_valid_grew(x, y);
    }
}

/// `resp_step` from what the two sides of a PATH_RESPONSE say.
pub proof fn lemma_resp_built(o: LdRun, n: LdRun, a: Paths, b: Paths, y: Seq<u8>, now: u64, rand: Seq<u8>)
    requires
        a.wf(),
        b.wf(),
        b.ids() == a.ids(),
        paths_idle(a, b),
        response_taken(a, b, y),
        exists|d: [u8; 8]| super::path_heard::paths_step(a, b, super::path_heard::PathWhy::Response(d), now, rand),
        forall|q: PathId| #[trigger] newly(a, b, q) ==> did_one(o, n, LdAct::Reset { q: path_slot(q) }) && o.now_state().v.cc.contains_key(path_slot(q))
            && o.now_state().v.cc[path_slot(q)].epoch < u32::MAX,
        (forall|q: PathId| !#[trigger] newly(a, b, q)) ==> n == o,
        forall|q1: PathId, q2: PathId| #[trigger] newly(a, b, q1) && #[trigger] newly(a, b, q2) ==> q1 == q2,
    ensures
        resp_step(o, n, a, b, y),
{
    reveal(super::path_heard::paths_step);
    lemma_stays_validated(a, b);
    if exists|q: PathId| #[trigger] newly(a, b, q) {
        let q = choose|q: PathId| #[trigger] newly(a, b, q);
        assert(resp_reset(o, n, a, b, q));
    }
}

} // verus!
