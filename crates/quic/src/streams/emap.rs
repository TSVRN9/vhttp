//! The stream map (9b4 OD4, scaffold QS-1): the entries on a `byteq::avl` tree keyed by stream id, viewed as the
//! sequence of entries in id order. Lookups, swaps, inserts and removals cost O(log n), the tree's height being at most
//! `map_ht()` for `max_entries()` entries.
// Keys and values bound for the proofs only (a popped key, a matched value) are unused in a plain `cargo build`.
#![allow(unused_variables)]
use super::*;
use crate::avl;
use crate::avl::Node;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;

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

/// The map's height bound: 10, since `min_nodes(11)` = 232 exceeds `max_entries()` = 111.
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
    assert(max_entries() == 111) by (compute_only);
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
        *final(t) is Some && avl::seq((*final(t))->0.left).len() == avl::seq((*old(t))->0.left).len(),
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


/// `tree_swap` on the Budget API.
fn tree_swap_b<V>(t: &mut avl::Tree<V>, k: u64, v: &mut V, Ghost(i): Ghost<int>, Tracked(bud): Tracked<&mut Budget>)
    requires
        avl::wf(*old(t)),
        0 <= i < avl::seq(*old(t)).len(),
        avl::seq(*old(t))[i].0 == k,
        old(bud).n() >= avl::ht(*old(t)),
    ensures
        final(bud).asked() <= old(bud).asked(),
        avl::wf(*final(t)),
        avl::ht(*final(t)) == avl::ht(*old(t)),
        avl::seq(*final(t)) == avl::seq(*old(t)).update(i, (k, *old(v))),
        *final(v) == avl::seq(*old(t))[i].1,
        *final(t) is Some && avl::seq((*final(t))->0.left).len() == avl::seq((*old(t))->0.left).len(),
        old(bud).n() - final(bud).n() <= avl::ht(*old(t)),
    decreases avl::ht(*old(t)),
{
    let ghost t0 = *t;
    proof {
        avl::lemma_wf_sorted(t0);
        avl::lemma_seq_node(t0);
    }
    tick(Tracked(bud), 1);
    let mut n = t.take().unwrap();
    let ghost (l0, r0) = (n.left, n.right);
    let ghost nl = avl::seq(l0).len() as int;
    proof {
        assert(avl::wf(l0) && avl::wf(r0));
    }
    if k < n.key {
        proof {
            if i >= nl {
                assert(avl::seq(t0)[nl].0 <= avl::seq(t0)[i].0);
            }
        }
        tree_swap_b(&mut n.left, k, v, Ghost(i), Tracked(bud));
        proof {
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
        tree_swap_b(&mut n.right, k, v, Ghost(i - nl - 1), Tracked(bud));
        proof {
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
}

/// `i` is the first index of `s` whose key exceeds `k`, and holds key `key`.
pub open spec fn first_gt<V>(s: Seq<(u64, V)>, k: u64, i: int, key: u64) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i].0 == key
    &&& key > k
    &&& forall|j: int| 0 <= j < i ==> #[trigger] s[j].0 <= k
}

/// The least key above `k`, if any: one descent.
fn tree_gt<V>(t: &avl::Tree<V>, k: u64) -> (r: (Option<u64>, Ghost<nat>))
    requires
        avl::wf(*t),
    ensures
        r.0 is Some ==> exists|i: int| #[trigger] first_gt(avl::seq(*t), k, i, r.0->0),
        r.0 is None ==> forall|j: int| 0 <= j < avl::seq(*t).len() ==> #[trigger] avl::seq(*t)[j].0 <= k,
        r.1@ <= avl::ht(*t) + 1,
    decreases *t,
{
    let ghost mut work: nat = 1;
    match t {
        None => (None, Ghost(work)),
        Some(b) => {
            proof {
                avl::lemma_seq_node(*t);
                avl::lemma_wf_sorted(*t);
                assert(avl::wf(b.left) && avl::wf(b.right));
                assert(avl::ht(b.left) + 1 <= avl::ht(*t) && avl::ht(b.right) + 1 <= avl::ht(*t));
            }
            let ghost nl = avl::seq(b.left).len() as int;
            if b.key <= k {
                let (r, Ghost(c)) = tree_gt(&b.right, k);
                proof {
                    work = work + c;
                    assert forall|j: int| 0 <= j <= nl implies #[trigger] avl::seq(*t)[j].0 <= k by {
                        if j < nl {
                            assert(avl::seq(*t)[j].0 < avl::seq(*t)[nl].0);
                        }
                    }
                    match r {
                        Some(key) => {
                            let i = choose|i: int| #[trigger] first_gt(avl::seq(b.right), k, i, key);
                            assert(avl::seq(*t)[nl + 1 + i] == avl::seq(b.right)[i]);
                            assert forall|j: int| 0 <= j < nl + 1 + i implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                if j > nl {
                                    assert(avl::seq(*t)[j] == avl::seq(b.right)[j - nl - 1]);
                                }
                            }
                            assert(first_gt(avl::seq(*t), k, nl + 1 + i, key));
                        },
                        None => {
                            assert forall|j: int| 0 <= j < avl::seq(*t).len() implies #[trigger] avl::seq(*t)[j].0
                                <= k by {
                                if j > nl {
                                    assert(avl::seq(*t)[j] == avl::seq(b.right)[j - nl - 1]);
                                }
                            }
                        },
                    }
                    assert(r is Some ==> exists|i: int| #[trigger] first_gt(avl::seq(*t), k, i, r->0));
                }
                (r, Ghost(work))
            } else {
                let (r, Ghost(c)) = tree_gt(&b.left, k);
                proof {
                    work = work + c;
                }
                match r {
                    Some(key) => {
                        let ghost i = choose|i: int| #[trigger] first_gt(avl::seq(b.left), k, i, key);
                        proof {
                            assert(avl::seq(*t)[i] == avl::seq(b.left)[i]);
                            assert forall|j: int| 0 <= j < i implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                assert(avl::seq(*t)[j] == avl::seq(b.left)[j]);
                            }
                            assert(first_gt(avl::seq(*t), k, i, key));
                        }
                        let res = Some(key);
                        proof {
                            assert(first_gt(avl::seq(*t), k, i, res->0));
                        }
                        (res, Ghost(work))
                    },
                    None => {
                        proof {
                            assert forall|j: int| 0 <= j < nl implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                assert(avl::seq(*t)[j] == avl::seq(b.left)[j]);
                            }
                            assert(first_gt(avl::seq(*t), k, nl, b.key));
                        }
                        let res = Some(b.key);
                        proof {
                            assert(first_gt(avl::seq(*t), k, nl, res->0));
                        }
                        (res, Ghost(work))
                    },
                }
            }
        },
    }
}

/// `tree_gt` on the Budget API.
pub(super) fn tree_gt_b<V>(t: &avl::Tree<V>, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
    requires
        avl::wf(*t),
        old(bud).n() >= avl::ht(*t) + 1,
    ensures
        final(bud).asked() <= old(bud).asked(),
        r is Some ==> exists|i: int| #[trigger] first_gt(avl::seq(*t), k, i, r->0),
        r is None ==> forall|j: int| 0 <= j < avl::seq(*t).len() ==> #[trigger] avl::seq(*t)[j].0 <= k,
        old(bud).n() - final(bud).n() <= avl::ht(*t) + 1,
    decreases *t,
{
    tick(Tracked(bud), 1);
    match t {
        None => None,
        Some(b) => {
            proof {
                avl::lemma_seq_node(*t);
                avl::lemma_wf_sorted(*t);
                assert(avl::wf(b.left) && avl::wf(b.right));
                assert(avl::ht(b.left) + 1 <= avl::ht(*t) && avl::ht(b.right) + 1 <= avl::ht(*t));
            }
            let ghost nl = avl::seq(b.left).len() as int;
            if b.key <= k {
                let r = tree_gt_b(&b.right, k, Tracked(bud));
                proof {
                    assert forall|j: int| 0 <= j <= nl implies #[trigger] avl::seq(*t)[j].0 <= k by {
                        if j < nl {
                            assert(avl::seq(*t)[j].0 < avl::seq(*t)[nl].0);
                        }
                    }
                    match r {
                        Some(key) => {
                            let i = choose|i: int| #[trigger] first_gt(avl::seq(b.right), k, i, key);
                            assert(avl::seq(*t)[nl + 1 + i] == avl::seq(b.right)[i]);
                            assert forall|j: int| 0 <= j < nl + 1 + i implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                if j > nl {
                                    assert(avl::seq(*t)[j] == avl::seq(b.right)[j - nl - 1]);
                                }
                            }
                            assert(first_gt(avl::seq(*t), k, nl + 1 + i, key));
                        },
                        None => {
                            assert forall|j: int| 0 <= j < avl::seq(*t).len() implies #[trigger] avl::seq(*t)[j].0
                                <= k by {
                                if j > nl {
                                    assert(avl::seq(*t)[j] == avl::seq(b.right)[j - nl - 1]);
                                }
                            }
                        },
                    }
                    assert(r is Some ==> exists|i: int| #[trigger] first_gt(avl::seq(*t), k, i, r->0));
                }
                r
            } else {
                let r = tree_gt_b(&b.left, k, Tracked(bud));
                match r {
                    Some(key) => {
                        proof {
                            let i = choose|i: int| #[trigger] first_gt(avl::seq(b.left), k, i, key);
                            assert(avl::seq(*t)[i] == avl::seq(b.left)[i]);
                            assert forall|j: int| 0 <= j < i implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                assert(avl::seq(*t)[j] == avl::seq(b.left)[j]);
                            }
                            assert(first_gt(avl::seq(*t), k, i, key));
                        }
                        Some(key)
                    },
                    None => {
                        proof {
                            assert forall|j: int| 0 <= j < nl implies #[trigger] avl::seq(*t)[j].0 <= k by {
                                assert(avl::seq(*t)[j] == avl::seq(b.left)[j]);
                            }
                            assert(first_gt(avl::seq(*t), k, nl, b.key));
                        }
                        let res = Some(b.key);
                        proof {
                            assert(first_gt(avl::seq(*t), k, nl, res->0));
                        }
                        res
                    },
                }
            }
        },
    }
}

// ---- The map ----

/// The entries, keyed by stream id, and their count.
pub(super) struct EntryMap {
    t: avl::Tree<Entry>,
    n: usize,
    /// Σ of the entries' send reservations (`val(e, 9)`, `Streams::tx_held`), kept so `send_room` is O(1).
    held: u64,
    /// ruling POLLC-R1: the ids of the entries owing a control frame (`pend::ent_ctl`), kept exact by every swap,
    /// insert and removal (`ix_ok`).
    ctl: avl::Tree<()>,
    /// The ids of the entries owing STREAM data whatever the credit (`pend::ent_own`).
    own: avl::Tree<()>,
    /// The ids of the entries with new STREAM bytes within their own credit (`pend::ent_dat`).
    dat: avl::Tree<()>,
}

/// An entry's sending part, if any, is well formed and has the application streams' queue capacity.
pub(super) open spec fn ent_ok(e: Entry) -> bool {
    e.send matches Some(p) ==> p.wf() && p.cap_spec() == STREAM_SEND_CAP as nat
}

/// The most one entry reserves: two full queues' (`SendStream::lemma_res_le`).
pub(super) open spec fn res_max() -> nat {
    2 * res_of(byteq::queue::MAX_QUEUE as nat)
}

/// An entry's reservation (`val(e, 9)`). O(1).
pub(super) fn ent_res(e: &Entry) -> (r: u64)
    requires
        ent_ok(*e),
    ensures
        r == val(*e, 9),
{
    match &e.send {
        Some(p) => p.reserved(),
        None => 0,
    }
}

/// Reservations of well-formed entries: each within `res_max()` and the sum, the sum within `len · res_max()`.
proof fn lemma_sum9(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> ent_ok(#[trigger] s[k]),
    ensures
        0 <= sum(s, 9) <= s.len() * res_max(),
        forall|k: int| 0 <= k < s.len() ==> 0 <= #[trigger] val(s[k], 9) <= res_max(),
        forall|k: int| 0 <= k < s.len() ==> val(#[trigger] s[k], 9) <= sum(s, 9),
    decreases s.len(),
{
    assert forall|k: int| 0 <= k < s.len() implies 0 <= #[trigger] val(s[k], 9) <= res_max() by {
        if let Some(p) = s[k].send {
            p.lemma_res_le();
        }
    }
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies ent_ok(#[trigger] t[k]) by {
            assert(t[k] == s[k]);
        }
        lemma_sum9(t);
        assert(val(s.last(), 9) == val(s[s.len() - 1], 9));
        assert forall|k: int| 0 <= k < s.len() implies val(#[trigger] s[k], 9) <= sum(s, 9) by {
            if k < t.len() {
                assert(t[k] == s[k]);
                assert(val(t[k], 9) <= sum(t, 9));
            }
        }
        assert(t.len() * res_max() + res_max() == s.len() * res_max()) by (nonlinear_arith)
            requires
                s.len() == t.len() + 1,
        ;
    }
}

/// The held sum after entry `i` of `v` becomes `e`: within a `u64`, every entry still well formed.
proof fn lemma_upd_held(v: Seq<Entry>, i: int, e: Entry, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        ent_ok(e),
        0 <= i < v.len() <= max_entries(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v.update(i, e)[k]),
        val(v[i], 9) <= h,
        sum(v.update(i, e), 9) == h - val(v[i], 9) + val(e, 9),
        sum(v.update(i, e), 9) <= u64::MAX,
{
    lemma_sum9(v);
    lemma_sum_update(v, i, e, 9);
    let w = v.update(i, e);
    assert forall|k: int| 0 <= k < v.len() implies ent_ok(#[trigger] w[k]) by {
        if k != i {
            assert(w[k] == v[k]);
        }
    }
    lemma_sum9(w);
    lemma_res_max(v.len());
}

/// `max_entries() + 1` reservations fit a `u64`.
proof fn lemma_res_max(n: nat)
    requires
        n <= max_entries() + 1,
    ensures
        n * res_max() <= u64::MAX,
{
    assert(res_max() == 3_221_225_472) by (compute_only);
    assert(max_entries() == 111) by (compute_only);
    assert(n * res_max() <= 112 * 3_221_225_472) by (nonlinear_arith)
        requires
            n <= 112,
            res_max() == 3_221_225_472,
    ;
}

/// The held sum after inserting `e` at `r`: within a `u64`, every entry still well formed.
proof fn lemma_ins_held(v: Seq<Entry>, r: int, e: Entry, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        ent_ok(e),
        0 <= r <= v.len() <= max_entries(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() + 1 ==> ent_ok(#[trigger] v.insert(r, e)[k]),
        sum(v.insert(r, e), 9) == h + val(e, 9),
        sum(v.insert(r, e), 9) <= u64::MAX,
{
    lemma_sum_insert(v, r, e, 9);
    lemma_ins_idx(v, r, e);
    let w = v.insert(r, e);
    assert forall|k: int| 0 <= k < v.len() + 1 implies ent_ok(#[trigger] w[k]) by {
        if k < r {
            assert(w[k] == v[k]);
        } else if k > r {
            assert(w[k] == v[k - 1]);
        }
    }
    lemma_sum9(w);
    lemma_res_max(w.len());
}

/// The held sum after removing entry `i`: every entry left well formed.
proof fn lemma_rm_held(v: Seq<Entry>, i: int, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        0 <= i < v.len(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() - 1 ==> ent_ok(#[trigger] v.remove(i)[k]),
        val(v[i], 9) <= h,
        sum(v.remove(i), 9) == h - val(v[i], 9),
{
    lemma_sum9(v);
    lemma_sum_remove(v, i, 9);
    let w = v.remove(i);
    assert forall|k: int| 0 <= k < v.len() - 1 implies ent_ok(#[trigger] w[k]) by {
        if k < i {
            assert(w[k] == v[k]);
        } else {
            assert(w[k] == v[k + 1]);
        }
    }
}

/// A descent's cost at height `h` within the map's.
pub(super) proof fn lemma_hc(c: nat, h: int)
    requires
        0 <= h <= map_ht(),
    ensures
        c * (h + 1) <= c * emap_ht1(),
{
    assert(c * (h + 1) <= c * (map_ht() + 1)) by (nonlinear_arith)
        requires
            0 <= h <= map_ht(),
    ;
}

/// A join's cost at the taller of two heights within the map's.
pub(super) proof fn lemma_hc2(c: nat, ha: int, hb: int)
    requires
        0 <= ha <= map_ht(),
        0 <= hb <= map_ht(),
    ensures
        c * (vstd::math::max(ha, hb) + 1) <= c * emap_ht1(),
{
    lemma_hc(c, vstd::math::max(ha, hb));
}

/// `c_rm()` as its three descents.
pub(super) proof fn lemma_rm_sum()
    ensures
        avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm(),
{
    assert(avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm())
        by (compute_only);
}

/// A removal's `pop_min` of the upper half: the entry, then keys above it, all below `a`'s.
proof fn lemma_rm_pop(a: avl::Tree<Entry>, b: avl::Tree<Entry>, b2: avl::Tree<Entry>, k2: u64, v: Entry, k: u64)
    requires
        avl::keys_lt(a, k),
        avl::keys_ge(b, k),
        seq![(k2, v)] + avl::seq(b2) == avl::seq(b),
    ensures
        avl::seq(b) == seq![(k2, v)] + avl::seq(b2),
        avl::seq(b)[0] == (k2, v),
        forall|x: int, y: int|
            0 <= x < avl::seq(a).len() && 0 <= y < avl::seq(b2).len() ==> #[trigger] avl::seq(a)[x].0
                < #[trigger] avl::seq(b2)[y].0,
{
    assert forall|j: int| 0 <= j < avl::seq(b2).len() implies #[trigger] avl::seq(b2)[j].0 >= k by {
        assert(avl::seq(b)[j + 1] == avl::seq(b2)[j]);
    }
    avl::lemma_join2_order(a, b2, k);
}

impl View for EntryMap {
    type V = Seq<Entry>;

    /// The entries in id order.
    closed spec fn view(&self) -> Seq<Entry> {
        avl::seq(self.t).map_values(|p: (u64, Entry)| p.1)
    }
}

/// A map lookup's or swap's descent (at most `map_ht()` levels), and a swap's three updates of the pending index (ruling POLLC-R1:
/// an insert or a removal in each set, `pend::c_ixu`).
pub open spec fn c_swap() -> nat {
    emap_ht1() + 3 * c_rm()
}

/// A dead map's swap (`em_swap_dead`): its descent only, the pending index being drained, not kept.
pub open spec fn c_swap_d() -> nat {
    emap_ht1()
}

/// `map_ht() + 1`: the most nodes one descent visits, its empty child included.
pub open spec fn emap_ht1() -> nat {
    map_ht() + 1
}

/// An insert: `split` at the new id, then `join` of the halves around it.
pub open spec fn c_ins() -> nat {
    (avl::c_split6() + avl::c_join()) * emap_ht1()
}

/// A removal: `split` at the id, `pop_min` of the upper half, `join2` of the rest.
pub open spec fn c_rm() -> nat {
    (avl::c_split6() + avl::c_pop() + avl::c_join2()) * emap_ht1()
}

/// The root's removal (`DeadStreams::reap`): `join2` of its subtrees, and a key popped from each pending set (so each
/// holds at most one key per entry left, ruling POLLC-R1).
pub open spec fn c_rm_root() -> nat {
    (avl::c_join2() + 3 * avl::c_pop()) * emap_ht1()
}

impl EntryMap {
    /// avl's search tree, its count, and each entry under its own id.
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.wf_core()
        &&& self.ix_ok()
    }

    /// ruling POLLC-R1: the pending sets hold exactly the due entries' ids.
    pub(super) closed spec fn ix_ok(&self) -> bool {
        &&& ix_exact(self@, self.ctl, 0)
        &&& ix_exact(self@, self.own, 1)
        &&& ix_exact(self@, self.dat, 2)
    }

    /// A dead map (`DeadStreams`): the pending sets no longer kept, each within one key per entry so the removals drain
    /// them.
    pub(super) closed spec fn wf_dead(&self) -> bool {
        &&& self.wf_core()
        &&& avl::wf(self.ctl)
        &&& avl::wf(self.own)
        &&& avl::wf(self.dat)
        &&& avl::seq(self.ctl).len() <= self.n
        &&& avl::seq(self.own).len() <= self.n
        &&& avl::seq(self.dat).len() <= self.n
    }

    /// The pending sets (empty tree when `None`).
    pub(super) closed spec fn ctl_set(&self) -> avl::Tree<()> {
        self.ctl
    }

    pub(super) closed spec fn own_set(&self) -> avl::Tree<()> {
        self.own
    }

    pub(super) closed spec fn dat_set(&self) -> avl::Tree<()> {
        self.dat
    }

    /// Set `kind` (`pend::ent_due`).
    pub(super) open spec fn ix_set_of(&self, kind: int) -> avl::Tree<()> {
        if kind == 0 {
            self.ctl_set()
        } else if kind == 1 {
            self.own_set()
        } else {
            self.dat_set()
        }
    }

    /// The pending sets are exact, each key an entry's id.
    pub(super) proof fn lemma_ix(&self)
        requires
            self.wf(),
        ensures
            ix_exact(self@, self.ctl_set(), 0),
            ix_exact(self@, self.own_set(), 1),
            ix_exact(self@, self.dat_set(), 2),
            forall|kind: int| ix_exact(self@, #[trigger] self.ix_set_of(kind), kind),
    {
    }

    /// The least id at least `c` in set `kind` (0 `ent_ctl`, 1 `ent_own`, 2 `ent_dat`): one descent.
    pub(super) fn em_ge_b(&self, kind: u8, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= emap_ht1(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r is None ==> forall|x: u64| #[trigger] avl::has_key(self.ix_set_of(kind as int), x) ==> x < c,
            r matches Some(k) ==> avl::has_key(self.ix_set_of(kind as int), k) && c <= k && forall|x: u64|
                #[trigger] avl::has_key(self.ix_set_of(kind as int), x) && c <= x ==> k <= x,
            old(bud).n() - final(bud).n() <= emap_ht1(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_ix_ht();
            assert(max_entries() == 111) by (compute_only);
        }
        if kind == 0 {
            ix_ge_b(&self.ctl, c, Tracked(bud))
        } else if kind == 1 {
            ix_ge_b(&self.own, c, Tracked(bud))
        } else {
            ix_ge_b(&self.dat, c, Tracked(bud))
        }
    }

    /// avl's search tree, its count, each entry under its own id, and the held sum.
    closed spec fn wf_core(&self) -> bool {
        &&& avl::wf(self.t)
        &&& self.n == avl::seq(self.t).len()
        &&& forall|i: int| 0 <= i < avl::seq(self.t).len() ==> (#[trigger] avl::seq(self.t)[i]).0 == avl::seq(
            self.t,
        )[i].1.id
        &&& forall|i: int| 0 <= i < self@.len() ==> ent_ok(#[trigger] self@[i])
        &&& self.held as int == sum(self@, 9)
    }

    /// The rank of the root's entry (`reap`'s, O(1) to reach).
    pub(super) closed spec fn root_rank(&self) -> int {
        match self.t {
            Some(b) => avl::seq(b.left).len() as int,
            None => 0,
        }
    }

    /// The count kept in exec.
    pub(super) closed spec fn n_spec(&self) -> nat {
        self.n as nat
    }

    /// The ids strictly increase, and the count is the entries'.
    pub(super) proof fn lemma_wf(&self)
        requires
            self.wf() || self.wf_dead(),
        ensures
            forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() ==> self@[i].id < self@[j].id,
            self.n_spec() == self@.len(),
            forall|k: int| 0 <= k < self@.len() ==> ent_ok(#[trigger] self@[k]),
    {
        avl::lemma_wf_sorted(self.t);
        let s = avl::seq(self.t);
        assert forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() implies self@[i].id
            < self@[j].id by {
            assert(s[i].0 == s[i].1.id && s[j].0 == s[j].1.id);
            assert(s[i].0 < s[j].0);
        }
    }

    /// The map's height bound.
    proof fn lemma_ht(&self)
        requires
            self.wf_core(),
            self@.len() <= max_entries(),
        ensures
            avl::ht(self.t) <= map_ht(),
            avl::seq(self.t).len() + 1 < pow2(63),
    {
        lemma_map_ht(self.t);
        lemma2_to64();
        lemma2_to64_rest();
        assert(max_entries() == 111) by (compute_only);
    }

    /// The pending sets' heights within the map's (each holds at most one key per entry).
    proof fn lemma_ix_ht(&self)
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            avl::seq(self.ctl).len() <= self@.len(),
            avl::seq(self.own).len() <= self@.len(),
            avl::seq(self.dat).len() <= self@.len(),
    {
        self.lemma_wf();
        lemma_ix_len(self@, self.ctl, 0);
        lemma_ix_len(self@, self.own, 1);
        lemma_ix_len(self@, self.dat, 2);
    }

    /// A live map leaves Open whole (`Streams::into_dead`).
    pub(super) proof fn lemma_to_dead(&self)
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            self.wf_dead(),
    {
        self.lemma_ix_ht();
    }

    /// No entry.
    pub(super) fn em_new() -> (r: EntryMap)
        ensures
            r.wf(),
            r@ == Seq::<Entry>::empty(),
    {
        let r = EntryMap { t: None, n: 0, held: 0, ctl: None, own: None, dat: None };
        proof {
            assert(r@ =~= Seq::<Entry>::empty());
            assert(avl::seq(r.ctl) =~= Seq::<(u64, ())>::empty());
        }
        r
    }

    /// How many entries. O(1).
    pub(super) fn em_len(&self) -> (r: usize)
        ensures
            r == self.n_spec(),
            self.wf() || self.wf_dead() ==> r == self@.len(),
    {
        self.n
    }

    /// Σ of the entries' send reservations (`Streams::tx_held`). O(1).
    pub(super) fn em_held(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == sum(self@, 9),
    {
        self.held
    }

    /// Whether stream `k` has an entry, and its rank if so: one descent and a compare.
    pub(super) fn em_find(&self, k: u64) -> (r: (bool, Ghost<usize>, Ghost<nat>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            r.0 == has_id(self@, k),
            r.0 ==> r.1@ < self@.len() && self@[r.1@ as int].id == k,
            r.2@ <= c_find(),
    {
        proof {
            self.lemma_ht();
            self.lemma_wf();
        }
        let (g, Ghost(c)) = avl::get_le(&self.t, k);
        proof {
            assert(c <= c_find()) by (nonlinear_arith)
                requires
                    c <= avl::c_get() * (avl::ht(self.t) + 1),
                    avl::ht(self.t) <= map_ht(),
                    c_find() == avl::c_get() * (map_ht() + 1) + 1,
                    avl::c_get() == 1,
            ;
        }
        let s = Ghost(avl::seq(self.t));
        match g {
            Some((key, v)) => {
                let ghost i = choose|i: int| #[trigger] avl::last_le(s@, k, i, key, *v);
                if key == k {
                    proof {
                        assert(self@[i].id == k);
                    }
                    (true, Ghost(i as usize), Ghost(c + 1))
                } else {
                    proof {
                        assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                            assert(self@[j].id == s@[j].0);
                            if j < i {
                                assert(s@[j].0 < s@[i].0);
                            }
                        }
                    }
                    (false, Ghost(0), Ghost(c + 1))
                }
            },
            None => {
                proof {
                    assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                        assert(self@[j].id == s@[j].0);
                        assert(s@[j].0 > k);
                    }
                }
                (false, Ghost(0), Ghost(c + 1))
            },
        }
    }

    /// The `i`-th entry, stream `k`'s: one descent.
    pub(super) fn em_get(&self, k: u64, Ghost(i): Ghost<usize>) -> (r: (&Entry, Ghost<nat>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
            i < self@.len(),
            self@[i as int].id == k,
        ensures
            *r.0 == self@[i as int],
            r.1@ <= c_swap(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let (g, Ghost(c)) = avl::get_le(&self.t, k);
        let ghost s = avl::seq(self.t);
        proof {
            assert(s[i as int].0 == k);
            if g is None {
                assert(s[i as int].0 > k);
            }
        }
        let (key, v) = g.unwrap();
        proof {
            let j = choose|j: int| #[trigger] avl::last_le(s, k, j, key, *v);
            if j < i {
                assert(s[i as int].0 > k);
            } else if j > i {
                assert(s[i as int].0 < s[j].0);
            }
            assert(c <= c_swap()) by (nonlinear_arith)
                requires
                    c <= avl::c_get() * (avl::ht(self.t) + 1),
                    avl::ht(self.t) <= map_ht(),
                    c_swap() >= map_ht() + 1,
                    avl::c_get() == 1,
            ;
        }
        (v, Ghost(c))
    }

    /// Swaps the `i`-th entry, stream `k`'s, with `*e`, another of stream `k`: one descent.
    pub(super) fn em_swap(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            r@ <= c_swap(),
    {
        proof {
            self.lemma_ht();
            self.lemma_ix_ht();
            self.lemma_wf();
        }
        let ghost s0 = avl::seq(self.t);
        let ghost e0 = *e;
        let ghost v0 = self@;
        let ghost (x0, z0, y0) = (self.ctl, self.own, self.dat);
        let ghost m0 = *self;
        let r_in = ent_res(e);
        let (nc, no, nd) = ent_bits(e);
        let Ghost(c) = tree_swap(&mut self.t, k, e, Ghost(i as int));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        // ruling POLLC-R1: the pending sets follow the entry.
        let (oc, oo, od) = ent_bits(e);
        let Ghost(c1) = ix_set(&mut self.ctl, k, oc, nc);
        let Ghost(c3) = ix_set(&mut self.own, k, oo, no);
        let Ghost(c2) = ix_set(&mut self.dat, k, od, nd);
        proof {
            let s1 = avl::seq(self.t);
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
            lemma_ix_swap(v0, x0, self.ctl, i as int, e0, 0);
            lemma_ix_swap(v0, z0, self.own, i as int, e0, 1);
            lemma_ix_swap(v0, y0, self.dat, i as int, e0, 2);
            assert(c <= emap_ht1()) by (nonlinear_arith)
                requires
                    c <= avl::ht(m0.t),
                    avl::ht(m0.t) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
        }
        Ghost(c + c1 + c3 + c2)
    }

    /// A dead map's swap: the tree only (the pending sets drain at removals, `em_remove_root`).
    pub(super) fn em_swap_dead(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry) -> (r: Ghost<nat>)
        requires
            old(self).wf_dead(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
        ensures
            final(self).wf_dead(),
            final(self).ctl_set() == old(self).ctl_set(),
            final(self).own_set() == old(self).own_set(),
            final(self).dat_set() == old(self).dat_set(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            r@ <= c_swap_d(),
    {
        proof {
            self.lemma_ht();
        }
        let ghost s0 = avl::seq(self.t);
        let ghost e0 = *e;
        let ghost v0 = self@;
        let r_in = ent_res(e);
        let Ghost(c) = tree_swap(&mut self.t, k, e, Ghost(i as int));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        proof {
            let s1 = avl::seq(self.t);
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
        }
        Ghost(c)
    }

    /// A dead map's swap: the tree only (the pending sets drain at removals, `em_remove_root`).
    pub(super) fn em_swap_dead_b(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_dead(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
            old(bud).n() >= c_swap_d(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf_dead(),
            final(self).ctl_set() == old(self).ctl_set(),
            final(self).own_set() == old(self).own_set(),
            final(self).dat_set() == old(self).dat_set(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            old(bud).n() - final(bud).n() <= c_swap_d(),
    {
        proof {
            self.lemma_ht();
        }
        let ghost s0 = avl::seq(self.t);
        let ghost e0 = *e;
        let ghost v0 = self@;
        let r_in = ent_res(e);
        tree_swap_b(&mut self.t, k, e, Ghost(i as int), Tracked(bud));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        proof {
            let s1 = avl::seq(self.t);
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
        }
    }

    /// The facts `em_insert` and `em_remove` share: the map split at `k` (absent from `b` but at its front).
    proof fn lemma_split_at(s0: Seq<(u64, Entry)>, a: avl::Tree<Entry>, b: avl::Tree<Entry>, k: u64)
        requires
            avl::sorted(s0),
            avl::seq(a) + avl::seq(b) == s0,
            avl::keys_lt(a, k),
            avl::keys_ge(b, k),
        ensures
            forall|j: int| 0 <= j < avl::seq(a).len() ==> #[trigger] s0[j] == avl::seq(a)[j],
            forall|j: int| 0 <= j < avl::seq(b).len() ==> #[trigger] s0[avl::seq(a).len() + j] == avl::seq(b)[j],
            forall|j: int| 0 <= j < s0.len() ==> ((#[trigger] s0[j]).0 < k <==> j < avl::seq(a).len()),
    {
        let na = avl::seq(a).len() as int;
        assert forall|j: int| 0 <= j < avl::seq(a).len() implies #[trigger] s0[j] == avl::seq(a)[j] by {}
        assert forall|j: int| 0 <= j < avl::seq(b).len() implies #[trigger] s0[na + j] == avl::seq(b)[j] by {}
        assert forall|j: int| 0 <= j < s0.len() implies ((#[trigger] s0[j]).0 < k <==> j < na) by {
            if j < na {
                assert(s0[j] == avl::seq(a)[j]);
            } else {
                assert(s0[j] == avl::seq(b)[j - na]);
            }
        }
    }

    /// `em_insert`'s view: the halves around the new entry, each entry under its id.
    proof fn lemma_insert_view(m0: EntryMap, m1: EntryMap, a: Seq<(u64, Entry)>, b: Seq<(u64, Entry)>, e: Entry)
        requires
            m0.wf_core(),
            m0@.len() <= max_entries(),
            avl::wf(m1.t),
            m1.n == m0.n + 1,
            ent_ok(e),
            m1.held as int == sum(m0@, 9) + val(e, 9),
            avl::seq(m0.t) == a + b,
            avl::seq(m1.t) == a + seq![(e.id, e)] + b,
        ensures
            m1.wf_core(),
            m1@ == m0@.insert(a.len() as int, e),
    {
        let (s0, s1) = (avl::seq(m0.t), avl::seq(m1.t));
        let na = a.len() as int;
        assert(s1 =~= s0.insert(na, (e.id, e)));
        assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
            if j < na {
                assert(s1[j] == s0[j]);
            } else if j > na {
                assert(s1[j] == s0[j - 1]);
            }
        }
        assert(m1@ =~= m0@.insert(na, e));
        assert(m0@.len() == s0.len());
        lemma_ins_held(m0@, na, e, sum(m0@, 9));
    }

    /// A removal's view: the halves around the removed entry, each entry under its id, the held sum less its
    /// reservation.
    proof fn lemma_remove_view(m0: EntryMap, m1: EntryMap, a: Seq<(u64, Entry)>, b: Seq<(u64, Entry)>, x: u64, v: Entry)
        requires
            m0.wf_core(),
            avl::wf(m1.t),
            m1.n == m0.n - 1,
            avl::seq(m0.t) == a + seq![(x, v)] + b,
            avl::seq(m1.t) == a + b,
            m1.held as int == m0.held - val(v, 9),
        ensures
            m1.wf_core(),
            m1@ == m0@.remove(a.len() as int),
            v == m0@[a.len() as int],
    {
        let (s0, s1) = (avl::seq(m0.t), avl::seq(m1.t));
        let na = a.len() as int;
        assert(s0[na] == (x, v));
        assert(s1 =~= s0.remove(na));
        assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
            if j < na {
                assert(s1[j] == s0[j]);
            } else {
                assert(s1[j] == s0[j + 1]);
            }
        }
        assert(m1@ =~= m0@.remove(na));
        lemma_rm_held(m0@, na, m0.held as int);
    }

    /// Inserts `e`, whose stream has no entry: `split` at its id, then `join` around it. Returns its rank.
    /// Inserts `e`, whose entry is idle (ruling POLLC-R1: the pending sets keep).
    pub(super) fn em_insert(&mut self, e: Entry) -> (r: (Ghost<usize>, Ghost<nat>))
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            ent_idle(e),
        ensures
            final(self).wf(),
            r.0@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r.0@ as int, e),
            r.1@ <= c_ins(),
    {
        let ghost m0 = *self;
        let r = self.em_ins_raw(e);
        proof {
            lemma_ix_insert(m0@, m0.ctl, r.0@ as int, e, 0);
            lemma_ix_insert(m0@, m0.own, r.0@ as int, e, 1);
            lemma_ix_insert(m0@, m0.dat, r.0@ as int, e, 2);
        }
        r
    }

    /// The insert's tree work, the pending sets untouched.
    fn em_ins_raw(&mut self, e: Entry) -> (r: (Ghost<usize>, Ghost<nat>))
        requires
            old(self).wf_core(),
            old(self)@.len() <= max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
        ensures
            final(self).wf_core(),
            final(self).ctl_set() == old(self).ctl_set(),
            final(self).own_set() == old(self).own_set(),
            final(self).dat_set() == old(self).dat_set(),
            r.0@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r.0@ as int, e),
            r.1@ <= c_ins(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let k = e.id;
        let t = self.t.take();
        let (a, b, Ghost(cs)) = avl::split(t, k);
        let ghost na = avl::seq(a).len() as int;
        proof {
            avl::lemma_split_cost(t0, a, b, cs);
            Self::lemma_split_at(s0, a, b, k);
            assert forall|j: int| 0 <= j < avl::seq(b).len() implies #[trigger] avl::seq(b)[j].0 > k by {
                assert(s0[na + j] == avl::seq(b)[j]);
                assert(old(self)@[na + j].id == s0[na + j].0);
            }
        }
        let ghost ev = e;
        let re = ent_res(&e);
        proof {
            lemma_ins_held(old(self)@, na, ev, self.held as int);
            lemma_sum_insert(old(self)@, na, ev, 9);
        }
        let (t2, Ghost(cj)) = avl::join(a, k, e, b);
        self.t = t2;
        self.n = self.n + 1;
        self.held = self.held + re;
        proof {
            Self::lemma_insert_view(*old(self), *self, avl::seq(a), avl::seq(b), ev);
            assert(c_ins() == avl::c_split6() * emap_ht1() + avl::c_join() * emap_ht1()) by (nonlinear_arith)
                requires
                    c_ins() == (avl::c_split6() + avl::c_join()) * emap_ht1(),
            ;
            assert(cj <= avl::c_join() * emap_ht1()) by (nonlinear_arith)
                requires
                    cj <= avl::c_join() * (vstd::math::abs(avl::ht(a) - avl::ht(b)) + 1),
                    avl::ht(a) <= map_ht(),
                    avl::ht(b) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(cs <= avl::c_split6() * emap_ht1()) by (nonlinear_arith)
                requires
                    cs <= avl::c_split6() * (avl::ht(t0) + 1),
                    avl::ht(t0) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
        }
        (Ghost(na as usize), Ghost(cs + cj))
    }

    /// Removes the `i`-th entry, stream `k`'s: `split` at `k`, `pop_min` of the upper half (the entry), `join2` of the
    /// rest.
    pub(super) fn em_remove(&mut self, k: u64, Ghost(i): Ghost<usize>) -> (r: (Entry, Ghost<nat>))
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            ent_idle(old(self)@[i as int]),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(i as int),
            r.0 == old(self)@[i as int],
            r.1@ <= c_rm(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let t = self.t.take();
        let (a, b, Ghost(cs)) = avl::split(t, k);
        let ghost na = avl::seq(a).len() as int;
        proof {
            avl::lemma_split_cost(t0, a, b, cs);
            Self::lemma_split_at(s0, a, b, k);
            assert(s0[i as int].0 == k);
            assert(na == i) by {
                if na < i {
                    assert(s0[na].0 < s0[i as int].0);
                }
            }
            assert(avl::seq(b).len() > 0);
        }
        let (b2, k2, v, Ghost(cp)) = avl::pop_min(b);
        proof {
            assert(avl::seq(b)[0] == (k2, v));
            assert(s0[na] == avl::seq(b)[0]);
            assert forall|j: int| 0 <= j < avl::seq(b2).len() implies #[trigger] avl::seq(b2)[j].0 >= k by {
                assert(avl::seq(b)[j + 1] == avl::seq(b2)[j]);
            }
            avl::lemma_join2_order(a, b2, k);
        }
        let (t2, Ghost(cj)) = avl::join2(a, b2);
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(v == old(self)@[i as int]);
            lemma_rm_held(old(self)@, i as int, old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        proof {
            assert(avl::seq(b) == seq![(k2, v)] + avl::seq(b2));
            assert(s0 =~= avl::seq(a) + seq![(k2, v)] + avl::seq(b2));
            Self::lemma_remove_view(*old(self), *self, avl::seq(a), avl::seq(b2), k2, v);
            assert(cs + cp + cj <= c_rm()) by (nonlinear_arith)
                requires
                    cs <= avl::c_split6() * (avl::ht(t0) + 1),
                    cp <= avl::c_pop() * (avl::ht(b) + 1),
                    cj <= avl::c_join2() * (vstd::math::max(avl::ht(a) as int, avl::ht(b2) as int) + 1),
                    avl::ht(t0) <= map_ht(),
                    avl::ht(a) <= map_ht(),
                    avl::ht(b) <= map_ht(),
                    avl::ht(b2) <= map_ht(),
                    c_rm() == (avl::c_split6() + avl::c_pop() + avl::c_join2()) * (map_ht() + 1),
            ;
        }
        proof {
            old(self).lemma_wf();
            lemma_ix_remove(old(self)@, self.ctl, i as int, 0);
            lemma_ix_remove(old(self)@, self.own, i as int, 1);
            lemma_ix_remove(old(self)@, self.dat, i as int, 2);
        }
        (v, Ghost(cs + cp + cj))
    }

    /// The first entry's id, if any: one descent of the left spine.
    pub(super) fn em_first(&self) -> (r: (Option<u64>, Ghost<nat>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            r.0 == if self@.len() > 0 {
                Some(self@[0].id)
            } else {
                None::<u64>
            },
            r.1@ <= c_swap(),
    {
        proof {
            self.lemma_ht();
        }
        let (g, Ghost(c)) = avl::first(&self.t);
        proof {
            assert(c <= c_swap()) by (nonlinear_arith)
                requires
                    c <= avl::c_first() * (avl::ht(self.t) + 1),
                    avl::ht(self.t) <= map_ht(),
                    c_swap() >= map_ht() + 1,
                    avl::c_first() == 1,
            ;
        }
        match g {
            Some((key, _v)) => (Some(key), Ghost(c)),
            None => (None, Ghost(c)),
        }
    }

    /// The id after the `i`-th entry's (stream `k`'s), if any: one descent.
    pub(super) fn em_next(&self, k: u64, Ghost(i): Ghost<usize>) -> (r: (Option<u64>, Ghost<nat>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
            i < self@.len(),
            self@[i as int].id == k,
        ensures
            r.0 == if i + 1 < self@.len() {
                Some(self@[i + 1].id)
            } else {
                None::<u64>
            },
            r.1@ <= c_swap(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s = avl::seq(self.t);
        let (g, Ghost(c)) = tree_gt(&self.t, k);
        proof {
            assert(s[i as int].0 == k);
            match g {
                Some(key) => {
                    let j = choose|j: int| #[trigger] first_gt(s, k, j, key);
                    if j <= i {
                        assert(s[j].0 <= s[i as int].0);
                    }
                    if j > i + 1 {
                        assert(s[i + 1].0 > s[i as int].0);
                        assert(s[i + 1].0 <= k);
                    }
                    assert(j == i + 1);
                    assert(self@[i + 1].id == s[i + 1].0);
                },
                None => {
                    if i + 1 < s.len() {
                        assert(s[i + 1].0 > s[i as int].0);
                    }
                },
            }
        }
        (g, Ghost(c))
    }

    /// The root's id and rank (`DeadStreams::reap` works the root: O(1) to reach, O(log n) to remove).
    pub(super) fn em_root(&self) -> (r: (u64, Ghost<usize>))
        requires
            self.wf_dead(),
            self@.len() > 0,
        ensures
            r.1@ == self.root_rank(),
            r.1@ < self@.len(),
            self@[r.1@ as int].id == r.0,
    {
        proof {
            avl::lemma_seq_node(self.t);
        }
        let b = self.t.as_ref().unwrap();
        proof {
            let s = avl::seq(self.t);
            let nl = avl::seq(b.left).len() as int;
            assert(s[nl] == (b.key, b.val));
        }
        (b.key, Ghost(avl::seq(b.left).len() as usize))
    }

    /// Removes the root's entry: `join2` of its subtrees.
    pub(super) fn em_remove_root(&mut self) -> (r: (Entry, Ghost<nat>))
        requires
            old(self).wf_dead(),
            old(self)@.len() > 0,
            old(self)@.len() <= max_entries(),
        ensures
            final(self).wf_dead(),
            final(self)@ == old(self)@.remove(old(self).root_rank()),
            r.0 == old(self)@[old(self).root_rank()],
            r.1@ <= c_rm_root(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
            avl::lemma_seq_node(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let n = self.t.take().unwrap();
        let Node { key: x, val: v, h: _, left: l, right: r } = *n;
        proof {
            assert(avl::wf(l) && avl::wf(r) && avl::keys_lt(l, x) && avl::keys_gt(r, x));
            assert(avl::ht(l) < avl::ht(t0) && avl::ht(r) < avl::ht(t0));
            assert forall|j: int| 0 <= j < avl::seq(r).len() implies #[trigger] avl::seq(r)[j].0 >= x by {}
            avl::lemma_join2_order(l, r, x);
            lemma2_to64();
            lemma2_to64_rest();
        }
        let (t2, Ghost(cj)) = avl::join2(l, r);
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(v == old(self)@[old(self).root_rank()]);
            lemma_rm_held(old(self)@, old(self).root_rank(), old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        proof {
            assert(s0 == avl::seq(l) + seq![(x, v)] + avl::seq(r));
            Self::lemma_remove_view(*old(self), *self, avl::seq(l), avl::seq(r), x, v);
            assert(cj <= avl::c_join2() * emap_ht1()) by (nonlinear_arith)
                requires
                    cj <= avl::c_join2() * (vstd::math::max(avl::ht(l) as int, avl::ht(r) as int) + 1),
                    avl::ht(l) <= map_ht(),
                    avl::ht(r) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(max_entries() == 111) by (compute_only);
        }
        // ruling POLLC-R1: each pending set drops a key, so it keeps within one per entry left.
        let Ghost(c1) = ix_drop1(&mut self.ctl);
        let Ghost(c3) = ix_drop1(&mut self.own);
        let Ghost(c2) = ix_drop1(&mut self.dat);
        proof {
            assert(cj + c1 + c3 + c2 <= c_rm_root()) by (nonlinear_arith)
                requires
                    cj <= avl::c_join2() * emap_ht1(),
                    c1 <= avl::c_pop() * emap_ht1(),
                    c2 <= avl::c_pop() * emap_ht1(),
                    c_rm_root() == (avl::c_join2() + 3 * avl::c_pop()) * emap_ht1(),
                    c3 <= avl::c_pop() * emap_ht1(),
            ;
        }
        (v, Ghost(cj + c1 + c3 + c2))
    }
}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
impl EntryMap {
    pub(super) fn em_find_b(&self, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, Ghost<usize>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= c_find(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r.0 == has_id(self@, k),
            r.0 ==> r.1@ < self@.len() && self@[r.1@ as int].id == k,
            old(bud).n() - final(bud).n() <= c_find(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_ht();
            self.lemma_wf();
            assert(avl::c_get() * (avl::ht(self.t) + 1) <= c_find() - 1) by (nonlinear_arith)
                requires
                    avl::ht(self.t) <= map_ht(),
                    c_find() == avl::c_get() * (map_ht() + 1) + 1,
                    avl::c_get() == 1,
            ;
        }
        tick(Tracked(bud), 1);
        let g = avl::get_le_b(&self.t, k, Tracked(bud));
        let s = Ghost(avl::seq(self.t));
        match g {
            Some((key, v)) => {
                let ghost i = choose|i: int| #[trigger] avl::last_le(s@, k, i, key, *v);
                if key == k {
                    proof {
                        assert(self@[i].id == k);
                    }
                    (true, Ghost(i as usize))
                } else {
                    proof {
                        assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                            assert(self@[j].id == s@[j].0);
                            if j < i {
                                assert(s@[j].0 < s@[i].0);
                            }
                        }
                    }
                    (false, Ghost(0))
                }
            },
            None => {
                proof {
                    assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                        assert(self@[j].id == s@[j].0);
                        assert(s@[j].0 > k);
                    }
                }
                (false, Ghost(0))
            },
        }
    }

    pub(super) fn em_get_b<'a>(&'a self, k: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: &'a Entry)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            i < self@.len(),
            self@[i as int].id == k,
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            *r == self@[i as int],
            old(bud).n() - final(bud).n() <= c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let g = avl::get_le_b(&self.t, k, Tracked(bud));
        let ghost s = avl::seq(self.t);
        proof {
            assert(s[i as int].0 == k);
            if g is None {
                assert(s[i as int].0 > k);
            }
        }
        let (key, v) = g.unwrap();
        proof {
            let j = choose|j: int| #[trigger] avl::last_le(s, k, j, key, *v);
            if j < i {
                assert(s[i as int].0 > k);
            } else if j > i {
                assert(s[i as int].0 < s[j].0);
            }
        }
        v
    }

    pub(super) fn em_swap_b(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * node_bytes::<()>(),
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            old(bud).n() - final(bud).n() <= c_swap(),
            final(bud).asked() <= old(bud).asked() + 3 * avl::node_bytes::<()>(),
    {
        proof {
            self.lemma_ht();
            self.lemma_ix_ht();
            self.lemma_wf();
        }
        let ghost s0 = avl::seq(self.t);
        let ghost e0 = *e;
        let ghost v0 = self@;
        let ghost (x0, z0, y0) = (self.ctl, self.own, self.dat);
        let ghost b0 = bud.n();
        let r_in = ent_res(e);
        let (nc, no, nd) = ent_bits(e);
        tree_swap_b(&mut self.t, k, e, Ghost(i as int), Tracked(bud));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
            assert(b0 - bud.n() <= emap_ht1());
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        // ruling POLLC-R1: the pending sets follow the entry.
        let (oc, oo, od) = ent_bits(e);
        ix_set_b(&mut self.ctl, k, oc, nc, Tracked(bud));
        ix_set_b(&mut self.own, k, oo, no, Tracked(bud));
        ix_set_b(&mut self.dat, k, od, nd, Tracked(bud));
        proof {
            let s1 = avl::seq(self.t);
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
            lemma_ix_swap(v0, x0, self.ctl, i as int, e0, 0);
            lemma_ix_swap(v0, z0, self.own, i as int, e0, 1);
            lemma_ix_swap(v0, y0, self.dat, i as int, e0, 2);
        }
    }

    /// `em_insert` on the Budget API.
    pub(super) fn em_insert_b(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            ent_idle(e),
            old(bud).n() >= c_ins(),
        ensures
            final(bud).asked() <= old(bud).asked() + node_bytes::<Entry>(),
            final(self).wf(),
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins(),
            final(bud).asked() <= old(bud).asked() + avl::node_bytes::<Entry>(),
    {
        let ghost m0 = *self;
        let r = self.em_ins_raw_b(e, Tracked(bud));
        proof {
            lemma_ix_insert(m0@, m0.ctl, r@ as int, e, 0);
            lemma_ix_insert(m0@, m0.own, r@ as int, e, 1);
            lemma_ix_insert(m0@, m0.dat, r@ as int, e, 2);
        }
        r
    }

    /// `em_insert_due` on the Budget API.
    pub(super) fn em_insert_due_b(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            old(bud).n() >= c_ins() + 3 * c_ixu(),
        ensures
            final(bud).asked() <= old(bud).asked() + node_bytes::<Entry>() + 3 * node_bytes::<()>(),
            final(self).wf(),
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins() + 3 * c_ixu(),
            final(bud).asked() <= old(bud).asked() + avl::node_bytes::<Entry>() + 3 * avl::node_bytes::<()>(),
    {
        let ghost m0 = *self;
        proof {
            self.lemma_ix_ht();
            if avl::has_key(self.ctl, e.id) {
                assert(has_id(m0@, e.id));
            }
            if avl::has_key(self.own, e.id) {
                assert(has_id(m0@, e.id));
            }
            if avl::has_key(self.dat, e.id) {
                assert(has_id(m0@, e.id));
            }
        }
        let (c, o, d) = ent_bits(&e);
        let k = e.id;
        let r = self.em_ins_raw_b(e, Tracked(bud));
        ix_set_b(&mut self.ctl, k, false, c, Tracked(bud));
        ix_set_b(&mut self.own, k, false, o, Tracked(bud));
        ix_set_b(&mut self.dat, k, false, d, Tracked(bud));
        proof {
            lemma_ix_insert_due(m0@, m0.ctl, self.ctl, r@ as int, e, 0);
            lemma_ix_insert_due(m0@, m0.own, self.own, r@ as int, e, 1);
            lemma_ix_insert_due(m0@, m0.dat, self.dat, r@ as int, e, 2);
        }
        r
    }

    fn em_ins_raw_b(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf_core(),
            old(self)@.len() <= max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            old(bud).n() >= c_ins(),
        ensures
            final(bud).asked() <= old(bud).asked() + node_bytes::<Entry>(),
            final(self).wf_core(),
            final(self).ctl_set() == old(self).ctl_set(),
            final(self).own_set() == old(self).own_set(),
            final(self).dat_set() == old(self).dat_set(),
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins(),
            final(bud).asked() <= old(bud).asked() + avl::node_bytes::<Entry>(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let ghost b0 = bud.n();
        let k = e.id;
        let t = self.t.take();
        proof {
            assert(avl::c_split6() * (avl::ht(t0) + 1) <= avl::c_split6() * emap_ht1()) by (nonlinear_arith)
                requires
                    avl::ht(t0) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(avl::c_split6() * emap_ht1() + avl::c_join() * emap_ht1() == c_ins()) by (compute_only);
            assert(avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm())
                by (compute_only);
            assert(t == t0);
        }
        let (a, b) = avl::split_b(t, k, Tracked(bud));
        let ghost na = avl::seq(a).len() as int;
        proof {
            avl::lemma_split_cost(t0, a, b, avl::c_join() * (avl::ht(a) + avl::ht(b) + 4 * (avl::ht(t0) + 1)) + avl::c_split() * (avl::ht(t0) + 1));
            Self::lemma_split_at(s0, a, b, k);
            assert forall|j: int| 0 <= j < avl::seq(b).len() implies #[trigger] avl::seq(b)[j].0 > k by {
                assert(s0[na + j] == avl::seq(b)[j]);
                assert(old(self)@[na + j].id == s0[na + j].0);
            }
            assert(avl::c_join() * (vstd::math::abs(avl::ht(a) - avl::ht(b)) + 1) <= avl::c_join() * emap_ht1())
                by (nonlinear_arith)
                requires
                    avl::ht(a) <= map_ht(),
                    avl::ht(b) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
        }
        let ghost ev = e;
        let re = ent_res(&e);
        proof {
            lemma_ins_held(old(self)@, na, ev, self.held as int);
            lemma_sum_insert(old(self)@, na, ev, 9);
        }
        let t2 = avl::join_b(a, k, e, b, Tracked(bud));
        self.t = t2;
        self.n = self.n + 1;
        self.held = self.held + re;
        proof {
            Self::lemma_insert_view(*old(self), *self, avl::seq(a), avl::seq(b), ev);
        }
        Ghost(na as usize)
    }

    pub(super) fn em_remove_b(&mut self, k: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: Entry)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            ent_idle(old(self)@[i as int]),
            old(bud).n() >= c_rm(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self)@ == old(self)@.remove(i as int),
            r == old(self)@[i as int],
            old(bud).n() - final(bud).n() <= c_rm(),
            final(bud).asked() <= old(bud).asked() + avl::node_bytes::<Entry>(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let t = self.t.take();
        proof {
            lemma_hc(avl::c_split6(), avl::ht(t0) as int);
            lemma_rm_sum();
            assert(t == t0);
        }
        let (a, b) = avl::split_b(t, k, Tracked(bud));
        proof {
            avl::lemma_split_cost(t0, a, b, avl::c_join() * (avl::ht(a) + avl::ht(b) + 4 * (avl::ht(t0) + 1)) + avl::c_split() * (avl::ht(t0) + 1));
            Self::lemma_rm_split(*old(self), a, b, k, i as int);
            lemma_hc(avl::c_pop(), avl::ht(b) as int);
        }
        let (b2, k2, v) = avl::pop_min_b(b, Tracked(bud));
        proof {
            lemma_rm_pop(a, b, b2, k2, v, k);
            lemma_hc2(avl::c_join2(), avl::ht(a) as int, avl::ht(b2) as int);
        }
        let t2 = avl::join2_b(a, b2, Tracked(bud));
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(s0 =~= avl::seq(a) + seq![(k2, v)] + avl::seq(b2));
            lemma_rm_held(old(self)@, i as int, old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        proof {
            Self::lemma_remove_view(*old(self), *self, avl::seq(a), avl::seq(b2), k2, v);
            old(self).lemma_wf();
            lemma_ix_remove(old(self)@, self.ctl, i as int, 0);
            lemma_ix_remove(old(self)@, self.own, i as int, 1);
            lemma_ix_remove(old(self)@, self.dat, i as int, 2);
        }
        v
    }

    /// A removal's `split` at the entry's id: the lower half holds the `i` entries before it, the upper half starts
    /// with it.
    proof fn lemma_rm_split(m0: EntryMap, a: avl::Tree<Entry>, b: avl::Tree<Entry>, k: u64, i: int)
        requires
            m0.wf(),
            0 <= i < m0@.len(),
            m0@[i].id == k,
            avl::seq(a) + avl::seq(b) == avl::seq(m0.t),
            avl::keys_lt(a, k),
            avl::keys_ge(b, k),
        ensures
            avl::seq(a).len() == i,
            avl::seq(b).len() > 0,
            avl::seq(m0.t)[i] == avl::seq(b)[0],
    {
        let s0 = avl::seq(m0.t);
        avl::lemma_wf_sorted(m0.t);
        Self::lemma_split_at(s0, a, b, k);
        let na = avl::seq(a).len() as int;
        assert(s0[i].0 == k);
        if na < i {
            assert(s0[na].0 < s0[i].0);
        }
        assert(na == i);
    }

    pub(super) fn em_first_b(&self, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == if self@.len() > 0 {
                Some(self@[0].id)
            } else {
                None::<u64>
            },
            old(bud).n() - final(bud).n() <= c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_ht();
        }
        let g = avl::first_b(&self.t, Tracked(bud));
        match g {
            Some((key, _v)) => Some(key),
            None => None,
        }
    }

    pub(super) fn em_next_b(&self, k: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            i < self@.len(),
            self@[i as int].id == k,
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == if i + 1 < self@.len() {
                Some(self@[i + 1].id)
            } else {
                None::<u64>
            },
            old(bud).n() - final(bud).n() <= c_swap(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
        }
        let ghost s = avl::seq(self.t);
        let g = tree_gt_b(&self.t, k, Tracked(bud));
        proof {
            assert(s[i as int].0 == k);
            match g {
                Some(key) => {
                    let j = choose|j: int| #[trigger] first_gt(s, k, j, key);
                    if j <= i {
                        assert(s[j].0 <= s[i as int].0);
                    }
                    if j > i + 1 {
                        assert(s[i + 1].0 > s[i as int].0);
                        assert(s[i + 1].0 <= k);
                    }
                    assert(j == i + 1);
                    assert(self@[i + 1].id == s[i + 1].0);
                },
                None => {
                    if i + 1 < s.len() {
                        assert(s[i + 1].0 > s[i as int].0);
                    }
                },
            }
        }
        g
    }

    /// The first entry whose id is at least `c`, and its rank: one descent (the poll cursor's resume point).
    pub(super) fn em_from_b(&self, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<u64>, Ghost<usize>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= c_swap(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r.0 matches Some(k) ==> r.1@ < self@.len() && self@[r.1@ as int].id == k,
            old(bud).n() - final(bud).n() <= c_swap(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_ht();
        }
        if c == 0 {
            let g = self.em_first_b(Tracked(bud));
            (g, Ghost(0))
        } else {
            let g = tree_gt_b(&self.t, c - 1, Tracked(bud));
            let ghost mut i: usize = 0;
            proof {
                if let Some(key) = g {
                    let j = choose|j: int| #[trigger] first_gt(avl::seq(self.t), (c - 1) as u64, j, key);
                    assert(self@[j].id == avl::seq(self.t)[j].0);
                    i = j as usize;
                }
            }
            (g, Ghost(i))
        }
    }

    pub(super) fn em_remove_root_b(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Entry)
        requires
            old(self).wf_dead(),
            old(self)@.len() > 0,
            old(self)@.len() <= max_entries(),
            old(bud).n() >= c_rm_root(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf_dead(),
            final(self)@ == old(self)@.remove(old(self).root_rank()),
            r == old(self)@[old(self).root_rank()],
            old(bud).n() - final(bud).n() <= c_rm_root(),
            final(bud).asked() <= old(bud).asked() + avl::node_bytes::<Entry>(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t);
            avl::lemma_seq_node(self.t);
        }
        let ghost s0 = avl::seq(self.t);
        let ghost t0 = self.t;
        let n = self.t.take().unwrap();
        let Node { key: x, val: v, h: _, left: l, right: r } = *n;
        proof {
            assert(avl::wf(l) && avl::wf(r) && avl::keys_lt(l, x) && avl::keys_gt(r, x));
            assert(avl::ht(l) < avl::ht(t0) && avl::ht(r) < avl::ht(t0));
            assert forall|j: int| 0 <= j < avl::seq(r).len() implies #[trigger] avl::seq(r)[j].0 >= x by {}
            avl::lemma_join2_order(l, r, x);
            lemma2_to64();
            lemma2_to64_rest();
            assert(avl::c_join2() * (vstd::math::max(avl::ht(l) as int, avl::ht(r) as int) + 1) <= avl::c_join2()
                * emap_ht1()) by (nonlinear_arith)
                requires
                    avl::ht(l) <= map_ht(),
                    avl::ht(r) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(max_entries() == 111) by (compute_only);
            assert(c_rm_root() == avl::c_join2() * emap_ht1() + 3 * (avl::c_pop() * emap_ht1())) by (nonlinear_arith)
                requires
                    c_rm_root() == (avl::c_join2() + 3 * avl::c_pop()) * emap_ht1(),
            ;
        }
        let t2 = avl::join2_b(l, r, Tracked(bud));
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(v == old(self)@[old(self).root_rank()]);
            lemma_rm_held(old(self)@, old(self).root_rank(), old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        // ruling POLLC-R1: each pending set drops a key, so it keeps within one per entry left.
        ix_drop1_b(&mut self.ctl, Tracked(bud));
        ix_drop1_b(&mut self.own, Tracked(bud));
        ix_drop1_b(&mut self.dat, Tracked(bud));
        proof {
            assert(s0 == avl::seq(l) + seq![(x, v)] + avl::seq(r));
            Self::lemma_remove_view(*old(self), *self, avl::seq(l), avl::seq(r), x, v);
        }
        v
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl EntryMap {
    /// Test support: the entries in id order, by an in-order walk.
    pub(super) fn entries_vec(&self) -> Vec<&Entry> {
        fn walk<'a>(t: &'a avl::Tree<Entry>, out: &mut Vec<&'a Entry>) {
            if let Some(b) = t {
                walk(&b.left, out);
                out.push(&b.val);
                walk(&b.right, out);
            }
        }
        let mut v = Vec::new();
        walk(&self.t, &mut v);
        v
    }
}
