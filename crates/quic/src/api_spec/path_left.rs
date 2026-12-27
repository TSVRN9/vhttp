//! What a call of the connection abandoned and validated (RFC 9000 §8.2.4, §9.3.2, §9.3.3): it gives up the wait for an answer that may
//! still come only on the path it leaves, and the order in which the paths were validated goes on.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::path_heard::{asked_of, hist_ran, lemma_hist_same, lemma_hist_trans, lemma_restarts_cut, restarts, tr, tr_grew, tr_same};
#[cfg(verus_keep_ghost)]
use crate::datagram::PathId;
use crate::path::Paths;

verus! {

/// From `a` to `b` each path's history grew, and so did the order of their validations; a challenge that waits for its answer was abandoned
/// on no path but the one the connection left.
#[verifier::opaque]
pub open spec fn paths_left(a: Paths, b: Paths) -> bool {
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() && #[trigger] restarts(tr(b, q), n) ==> asked_of(a, b) == Some(q)
    &&& hist_ran(a, b)
}

/// The same paths.
pub proof fn lemma_left_same(a: Paths)
    ensures
        paths_left(a, a),
{
    reveal(paths_left);
    lemma_hist_same(a, a);
}

/// Nothing happened to any path.
pub proof fn lemma_left_still(a: Paths, b: Paths)
    requires
        tr_same(a, b),
    ensures
        paths_left(a, b),
{
    reveal(paths_left);
    reveal(tr_same);
    lemma_hist_same(a, b);
}

/// Two calls, of which one at most moved the connection.
pub proof fn lemma_left_trans(a: Paths, b: Paths, c: Paths)
    requires
        paths_left(a, b),
        paths_left(b, c),
        b.active_spec() == a.active_spec() || c.active_spec() == b.active_spec(),
    ensures
        paths_left(a, c),
{
    reveal(paths_left);
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
        assert(tr_grew(tr(b, q), tr(c, q)));
        assert forall|i: int| 0 <= i < tr(a, q).len() implies #[trigger] tr(c, q)[i] == tr(a, q)[i] by {
            assert(tr(b, q)[i] == tr(a, q)[i]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() && #[trigger] restarts(tr(c, q), n) implies asked_of(a, c) == Some(q) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        lemma_restarts_cut(tr(b, q), tr(c, q), n);
    }
    lemma_hist_trans(a, b, c);
}

} // verus!
