//! The stream map (9b4 OD4, scaffold QS-1): the entries on a `byteq::avl` tree keyed by stream id, viewed as the
//! sequence of entries in id order. Lookups, swaps, inserts and removals cost O(log n), the tree's height being at most
//! `map_ht()` for `max_entries()` entries.
use super::*;
use crate::avl;

verus! {

/// The fewest entries an avl tree of height `h` holds: `N(h) = N(h-1) + N(h-2) + 1`.
pub open spec fn min_nodes(h: nat) -> nat
    decreases h,
{
    if h == 0 {
        0
    } else if h == 1 {
        1
    } else {
        min_nodes((h - 1) as nat) + min_nodes((h - 2) as nat) + 1
    }
}

proof fn lemma_min_nodes_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        min_nodes(a) <= min_nodes(b),
    decreases b,
{
    if a < b {
        lemma_min_nodes_mono(a, (b - 1) as nat);
    }
}

/// An avl tree of height `h` holds at least `min_nodes(h)` entries.
pub proof fn lemma_min_nodes<V>(t: avl::Tree<V>)
    requires
        avl::wf(t),
    ensures
        avl::seq(t).len() >= min_nodes(avl::ht(t)),
    decreases t,
{
    if let Some(b) = t {
        let (l, r) = (b.left, b.right);
        assert(avl::wf(l) && avl::wf(r));
        assert(avl::seq(t).len() == avl::seq(l).len() + 1 + avl::seq(r).len());
        lemma_min_nodes(l);
        lemma_min_nodes(r);
        let h = avl::ht(t);
        if h >= 2 {
            if avl::ht(l) >= avl::ht(r) {
                lemma_min_nodes_mono((h - 2) as nat, avl::ht(r));
            } else {
                lemma_min_nodes_mono((h - 2) as nat, avl::ht(l));
            }
        }
    }
}

/// The map's height bound: 10, since `min_nodes(11)` = 232 exceeds `max_entries()` = 203.
pub open spec fn map_ht() -> nat {
    10
}

/// A tree of at most `max_entries()` entries is at most `map_ht()` high.
pub proof fn lemma_map_ht<V>(t: avl::Tree<V>)
    requires
        avl::wf(t),
        avl::seq(t).len() <= max_entries(),
    ensures
        avl::ht(t) <= map_ht(),
{
    lemma_min_nodes(t);
    assert(max_entries() == 203) by (compute_only);
    assert(min_nodes(11) == 232) by (compute_only);
    if avl::ht(t) > 10 {
        lemma_min_nodes_mono(11, avl::ht(t));
    }
}

/// Swaps the value under key `k` (the `i`-th entry) with `*v`: one descent, the tree's shape and keys unchanged.
fn tree_swap<V>(t: &mut avl::Tree<V>, k: u64, v: &mut V, Ghost(i): Ghost<int>) -> (r: Ghost<nat>)
    requires
        avl::wf(*old(t)),
        0 <= i < avl::seq(*old(t)).len(),
        avl::seq(*old(t))[i].0 == k,
    ensures
        avl::wf(*final(t)),
        avl::ht(*final(t)) == avl::ht(*old(t)),
        avl::seq(*final(t)) == avl::seq(*old(t)).update(i, (k, *old(v))),
        *final(v) == avl::seq(*old(t))[i].1,
        r@ <= avl::ht(*old(t)),
    decreases avl::ht(*old(t)),
{
    let ghost t0 = *t;
    proof {
        avl::lemma_wf_sorted(t0);
        avl::lemma_seq_node(t0);
    }
    let mut n = t.take().unwrap();
    let ghost (l0, r0) = (n.left, n.right);
    let ghost nl = avl::seq(l0).len() as int;
    proof {
        assert(avl::wf(l0) && avl::wf(r0));
    }
    let ghost mut work: nat = 1;
    if k < n.key {
        proof {
            if i >= nl {
                assert(avl::seq(t0)[nl].0 <= avl::seq(t0)[i].0);
            }
        }
        let Ghost(c) = tree_swap(&mut n.left, k, v, Ghost(i));
        proof {
            work = work + c;
            assert forall|j: int| 0 <= j < avl::seq(n.left).len() implies #[trigger] avl::seq(n.left)[j].0 < n.key by {
                assert(avl::seq(n.left)[j].0 == avl::seq(l0)[j].0);
            }
        }
    } else if k > n.key {
        proof {
            if i <= nl {
                assert(avl::seq(t0)[i].0 <= avl::seq(t0)[nl].0);
            }
        }
        let Ghost(c) = tree_swap(&mut n.right, k, v, Ghost(i - nl - 1));
        proof {
            work = work + c;
            assert forall|j: int| 0 <= j < avl::seq(n.right).len() implies #[trigger] avl::seq(n.right)[j].0 > n.key by {
                assert(avl::seq(n.right)[j].0 == avl::seq(r0)[j].0);
            }
        }
    } else {
        proof {
            if i < nl {
                assert(avl::seq(t0)[i].0 < avl::seq(t0)[nl].0);
            } else if i > nl {
                assert(avl::seq(t0)[nl].0 < avl::seq(t0)[i].0);
            }
        }
        core::mem::swap(&mut n.val, v);
    }
    *t = Some(n);
    proof {
        avl::lemma_seq_node(*t);
        assert(avl::seq(*t) =~= avl::seq(t0).update(i, (k, *old(v))));
    }
    Ghost(work)
}

} // verus!
