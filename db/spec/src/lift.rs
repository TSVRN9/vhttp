//! Carrying crash safety up one layer: if the layer above reads its state out of the layer below by `f` (`None` when the
//! lower state is not one it could have written), its history is `lift` of the lower one, and `durable` and `atomic` follow.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::disk::*;
#[allow(unused_imports)]
use crate::seams::*;

verus! {

pub open spec fn then<S, T>(r: Option<S>, f: spec_fn(S) -> Option<T>) -> Option<T> {
    match r {
        Some(s) => f(s),
        None => None,
    }
}

pub open spec fn lift_set<S, T>(a: ISet<Option<S>>, f: spec_fn(S) -> Option<T>) -> ISet<Option<T>> {
    ISet::new(|r: Option<T>| exists|s: Option<S>| #[trigger] a.contains(s) && then(s, f) == r)
}

pub open spec fn lift<S, T>(h: History<S>, f: spec_fn(S) -> Option<T>) -> History<T> {
    Seq::new(h.len(), |k: int| lift_set(h[k], f))
}

pub proof fn lemma_lift_durable<S, T>(h: History<S>, f: spec_fn(S) -> Option<T>, s: S, t: T)
    requires
        durable(h, s),
        f(s) == Some(t),
    ensures
        durable(lift(h, f), t),
{
    let a = h.last();
    assert(a.contains(Some(s)));
    assert(lift(h, f).last() == lift_set(a, f));
    assert forall|r: Option<T>| lift_set(a, f).contains(r) <==> r == Some(t) by {
        if r == Some(t) {
            assert(then(Some(s), f) == r);
        }
    }
    assert(lift_set(a, f) =~= iset![Some(t)]);
}

pub proof fn lemma_lift_atomic<S, T>(h0: History<S>, h1: History<S>, f: spec_fn(S) -> Option<T>, s0: S, s1: S, t0: T, t1: T)
    requires
        atomic(h0, h1, s0, s1),
        f(s0) == Some(t0),
        f(s1) == Some(t1),
    ensures
        atomic(lift(h0, f), lift(h1, f), t0, t1),
{
    let (l0, l1) = (lift(h0, f), lift(h1, f));
    assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l1[k] == l0[k] by {
        assert(h1[k] == h0[k]);
    }
    assert forall|k: int, r: Option<T>| l0.len() <= k < l1.len() && #[trigger] l1[k].contains(r) implies r == Some(t0) || r
        == Some(t1) by {
        let s = choose|s: Option<S>| #[trigger] h1[k].contains(s) && then(s, f) == r;
        assert(h1[k].contains(s));
    }
}

/// Recovering in two steps is recovering the lower state and reading the upper one out of it.
pub proof fn lemma_lift_history<S, T>(
    t: Seq<DiskState>,
    lo: spec_fn(Seq<Seq<u8>>) -> Option<S>,
    f: spec_fn(S) -> Option<T>,
    hi: spec_fn(Seq<Seq<u8>>) -> Option<T>,
)
    requires
        forall|img: Seq<Seq<u8>>| #[trigger] hi(img) == then(lo(img), f),
    ensures
        history(t, hi) =~= lift(history(t, lo), f),
{
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] history(t, hi)[k] == lift(history(t, lo), f)[k] by {
        let (a, b) = (recoveries(t[k], hi), lift_set(recoveries(t[k], lo), f));
        assert forall|r: Option<T>| a.contains(r) <==> b.contains(r) by {
            if a.contains(r) {
                let img = choose|img: Seq<Seq<u8>>| #[trigger] crash_image(t[k], img) && hi(img) == r;
                assert(recoveries(t[k], lo).contains(lo(img)));
            }
            if b.contains(r) {
                let s = choose|s: Option<S>| #[trigger] recoveries(t[k], lo).contains(s) && then(s, f) == r;
                let img = choose|img: Seq<Seq<u8>>| #[trigger] crash_image(t[k], img) && lo(img) == s;
                assert(hi(img) == r);
            }
        }
        assert(a =~= b);
    }
}

/// Two atomic steps in a row where the first changes nothing.
pub proof fn lemma_atomic_trans<S>(h0: History<S>, h1: History<S>, h2: History<S>, a: S, b: S, c: S)
    requires
        atomic(h0, h1, a, b),
        atomic(h1, h2, b, c),
        a == b || b == c,
    ensures
        atomic(h0, h2, a, c),
{
    assert forall|k: int| 0 <= k < h0.len() implies #[trigger] h2[k] == h0[k] by {
        assert(h1[k] == h0[k]);
    }
    assert forall|k: int, r: Option<S>| h0.len() <= k < h2.len() && #[trigger] h2[k].contains(r) implies r == Some(a) || r
        == Some(c) by {
        if k < h1.len() {
            assert(h2[k] == h1[k]);
            assert(h1[k].contains(r));
        }
    }
}

} // verus!
