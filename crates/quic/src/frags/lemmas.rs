use super::*;
use vstd::prelude::*;

verus! {

broadcast use vstd::set_lib::range_set_properties;

// ---- `insert` and `take_front`.

/// `insert`'s cost constants: at most `c_ins1() · (h + 1) · (d / K + 4) + c_ins2() · (d + 4K)`.
pub(super) open spec fn c_ins1() -> nat {
    28
}

pub(super) open spec fn c_ins2() -> nat {
    11
}

/// `take_front`'s: at most `c_tf1() · (h + 1) · (max / K + 3) + c_tf2() · (max + CAP)`.
pub(super) open spec fn c_tf1() -> nat {
    8
}

pub(super) open spec fn c_tf2() -> nat {
    10
}

/// A stored height is at most 126.
pub(super) proof fn lemma_ht_le<V>(t: Tree<V>)
    requires
        crate::avl::wf(t),
    ensures
        ht(t) <= 126,
{
    if let Some(b) = t {
        assert(b.h <= 126);
    }
}

/// Under `ok` a position is in at most one chunk, whose byte `at` gives.
pub(super) proof fn lemma_at_ok(f: Seq<(nat, Seq<u8>)>)
    requires
        ok(f),
    ensures
        forall|i: int, k: nat| #[trigger] inf(f, i, k) ==> pos(f).contains(k) && at(f, k) == f[i].1[k - f[i].0],
{
    assert forall|i: int, k: nat| #[trigger] inf(f, i, k) implies pos(f).contains(k) && at(f, k) == f[i].1[k
        - f[i].0] by {
        let t = choose|t: int| inf(f, t, k);
        if t < i {
            assert(end(f[t]) <= f[i].0);
        } else if t > i {
            assert(end(f[i]) <= f[t].0);
        }
        assert(end(f[i]) <= VARINT_MAX);
    }
}

/// A slice of chunks in order is in order.
pub(super) proof fn lemma_ok_sub(f: Seq<(nat, Seq<u8>)>, a: int, b: int)
    requires
        ok(f),
        0 <= a <= b <= f.len(),
    ensures
        ok(f.subrange(a, b)),
{
    let g = f.subrange(a, b);
    assert forall|i: int| #![trigger g[i]] 0 <= i < g.len() implies 0 < g[i].1.len() <= CAP && end(g[i])
        <= VARINT_MAX by {
        assert(g[i] == f[a + i]);
    }
    assert forall|i: int, j: int| #![trigger g[i], g[j]] 0 <= i < j < g.len() implies end(g[i]) <= g[j].0 by {
        assert(g[i] == f[a + i] && g[j] == f[a + j]);
    }
    assert forall|i: int| #[trigger] fol(g, i) implies g[i].1.len() >= K by {
        assert(g[i] == f[a + i] && g[i - 1] == f[a + i - 1]);
        assert(fol(f, a + i));
    }
}

/// Both halves of chunks in order are in order.
pub(super) proof fn lemma_ok_split(x: Seq<(nat, Seq<u8>)>, y: Seq<(nat, Seq<u8>)>)
    requires
        ok(x + y),
    ensures
        ok(x),
        ok(y),
{
    lemma_ok_sub(x + y, 0, x.len() as int);
    lemma_ok_sub(x + y, x.len() as int, (x + y).len() as int);
    assert((x + y).subrange(0, x.len() as int) =~= x);
    assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);
}

/// `lemma_ok_cat`'s first conjunct: every chunk of `a + b` is a non-empty chunk of at most `CAP` ending by
/// `VARINT_MAX`.
pub(super) proof fn lemma_ok_cat_bounds(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        ok(a),
        ok(b),
    ensures
        forall|i: int| #![trigger (a + b)[i]] 0 <= i < (a + b).len() ==> 0 < (a + b)[i].1.len() <= CAP && end(
            (a + b)[i],
        ) <= VARINT_MAX,
{
    let g = a + b;
    let n = a.len() as int;
    assert forall|i: int| #![trigger g[i]] 0 <= i < g.len() implies 0 < g[i].1.len() <= CAP && end(g[i])
        <= VARINT_MAX by {
        if i < n {
            assert(g[i] == a[i]);
        } else {
            assert(g[i] == b[i - n]);
        }
    }
}

/// `lemma_ok_cat`'s second conjunct: the chunks of `a + b` are in order and disjoint.
pub(super) proof fn lemma_ok_cat_order(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        ok(a),
        ok(b),
        a.len() > 0 && b.len() > 0 ==> end(a.last()) <= b[0].0,
    ensures
        forall|i: int, j: int| #![trigger (a + b)[i], (a + b)[j]] 0 <= i < j < (a + b).len() ==> end((a + b)[i]) <= (a
            + b)[j].0,
{
    let g = a + b;
    let n = a.len() as int;
    assert forall|i: int, j: int| #![trigger g[i], g[j]] 0 <= i < j < g.len() implies end(g[i]) <= g[j].0 by {
        if j < n {
            assert(g[i] == a[i] && g[j] == a[j]);
        } else if i >= n {
            assert(g[i] == b[i - n] && g[j] == b[j - n]);
        } else {
            assert(g[i] == a[i] && g[j] == b[j - n]);
            assert(a.last() == a[n - 1]);
            if i < n - 1 {
                assert(end(a[i]) <= a[n - 1].0);
            }
            if j > n {
                assert(end(b[0]) <= b[j - n].0);
            }
        }
    }
}

/// `lemma_ok_cat`'s third conjunct: every follower of `a + b` holds at least `K` bytes.
pub(super) proof fn lemma_ok_cat_fol(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        ok(a),
        ok(b),
        a.len() > 0 && b.len() > 0 && end(a.last()) == b[0].0 ==> b[0].1.len() >= K,
    ensures
        forall|i: int| #[trigger] fol(a + b, i) ==> (a + b)[i].1.len() >= K,
{
    let g = a + b;
    let n = a.len() as int;
    assert forall|i: int| #[trigger] fol(g, i) implies g[i].1.len() >= K by {
        if i < n {
            assert(g[i] == a[i] && g[i - 1] == a[i - 1]);
            assert(fol(a, i));
        } else if i == n {
            assert(g[i] == b[0] && g[i - 1] == a[n - 1]);
            assert(a.last() == a[n - 1]);
        } else {
            assert(g[i] == b[i - n] && g[i - 1] == b[i - n - 1]);
            assert(fol(b, i - n));
        }
    }
}

/// Two runs of chunks in order, the second starting at or after the first's end (as a follower if there).
pub(super) proof fn lemma_ok_cat(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        ok(a),
        ok(b),
        a.len() > 0 && b.len() > 0 ==> end(a.last()) <= b[0].0,
        a.len() > 0 && b.len() > 0 && end(a.last()) == b[0].0 ==> b[0].1.len() >= K,
    ensures
        ok(a + b),
{
    lemma_ok_cat_bounds(a, b);
    lemma_ok_cat_order(a, b);
    lemma_ok_cat_fol(a, b);
}

/// The positions of a concatenation.
pub(super) proof fn lemma_pos_cat(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    ensures
        pos(a + b) == pos(a) + pos(b),
{
    let g = a + b;
    let n = a.len() as int;
    assert forall|k: nat| #[trigger] pos(g).contains(k) <==> (pos(a) + pos(b)).contains(k) by {
        if pos(g).contains(k) {
            let i = choose|i: int| inf(g, i, k);
            if i < n {
                assert(g[i] == a[i]);
                assert(inf(a, i, k));
            } else {
                assert(g[i] == b[i - n]);
                assert(inf(b, i - n, k));
            }
        }
        if pos(a).contains(k) {
            let i = choose|i: int| inf(a, i, k);
            assert(g[i] == a[i]);
            assert(inf(g, i, k));
        }
        if pos(b).contains(k) {
            let i = choose|i: int| inf(b, i, k);
            assert(g[n + i] == b[i]);
            assert(inf(g, n + i, k));
        }
    }
    assert(pos(g) =~= pos(a) + pos(b));
}

/// `mp` over a concatenation.
pub(super) proof fn lemma_mp_cat(a: Seq<(u64, CapVec<u8>)>, b: Seq<(u64, CapVec<u8>)>)
    ensures
        mp(a + b) == mp(a) + mp(b),
{
    assert(mp(a + b) =~= mp(a) + mp(b));
}

// ---- `run_end`: the end of the run holding a position.

/// The number of chunks of `f` starting in `[lo, hi)`.
pub(super) open spec fn nch(f: Seq<(nat, Seq<u8>)>, lo: nat, hi: nat) -> nat
    decreases f.len(),
{
    if f.len() == 0 {
        0
    } else {
        nch(f.drop_last(), lo, hi) + if lo <= f.last().0 < hi {
            1nat
        } else {
            0
        }
    }
}

/// No chunk starting in `[lo, hi)`: none counted.
pub(super) proof fn lemma_nch_out(f: Seq<(nat, Seq<u8>)>, lo: nat, hi: nat)
    requires
        forall|j: int| 0 <= j < f.len() ==> !(lo <= #[trigger] f[j].0 < hi),
    ensures
        nch(f, lo, hi) == 0,
    decreases f.len(),
{
    if f.len() > 0 {
        let g = f.drop_last();
        assert forall|j: int| 0 <= j < g.len() implies !(lo <= #[trigger] g[j].0 < hi) by {
            assert(g[j] == f[j]);
        }
        lemma_nch_out(g, lo, hi);
        assert(f.last() == f[f.len() - 1]);
    }
}

/// Every chunk starting below `h1 <= h2`: the count up to `h1` is the count up to `h2`.
pub(super) proof fn lemma_nch_hi(f: Seq<(nat, Seq<u8>)>, lo: nat, h1: nat, h2: nat)
    requires
        h1 <= h2,
        forall|j: int| 0 <= j < f.len() ==> #[trigger] f[j].0 < h1,
    ensures
        nch(f, lo, h1) == nch(f, lo, h2),
    decreases f.len(),
{
    if f.len() > 0 {
        let g = f.drop_last();
        assert forall|j: int| 0 <= j < g.len() implies #[trigger] g[j].0 < h1 by {
            assert(g[j] == f[j]);
        }
        lemma_nch_hi(g, lo, h1, h2);
        assert(f.last() == f[f.len() - 1]);
    }
}

/// `a / K + 1 == (a + K) / K`, and division by `K` is monotone.
pub(super) proof fn lemma_div_k(a: nat, b: nat)
    requires
        a + K <= b,
    ensures
        a / (K as nat) + 1 <= b / (K as nat),
{
    vstd::arithmetic::div_mod::lemma_hoist_over_denominator(a as int, 1, K as nat);
    vstd::arithmetic::div_mod::lemma_div_is_ordered((a + K) as int, b as int, K as int);
}

/// The last chunk of `f` starts past `lo` with `[lo, its start)` held: it is a follower.
pub(super) proof fn lemma_nch_fol(f: Seq<(nat, Seq<u8>)>, lo: nat)
    requires
        ok(f),
        f.len() > 0,
        lo < f.last().0,
        pos(f).contains((f.last().0 - 1) as nat),
    ensures
        f.last().1.len() >= K,
{
    let n = f.len() - 1;
    let g = f.drop_last();
    lemma_pos_last(f);
    assert(pos(g).contains((f.last().0 - 1) as nat));
    lemma_pos_last(g);
    assert(g.last() == f[n - 1]);
    assert(end(f[n - 1]) <= f[n].0);
    assert(fol(f, n));
}

/// `[lo, hi)` held, every chunk starting there ending by `hi`: at most `1 + (hi − lo)/K` such chunks (all but the
/// first are followers lying inside).
pub(super) proof fn lemma_nch_tight(f: Seq<(nat, Seq<u8>)>, lo: nat, hi: nat)
    requires
        lo <= hi,
        ok(f),
        forall|k: nat| lo <= k < hi ==> #[trigger] pos(f).contains(k),
        forall|j: int| 0 <= j < f.len() && lo <= #[trigger] f[j].0 < hi ==> end(f[j]) <= hi,
    ensures
        nch(f, lo, hi) <= 1 + ((hi - lo) as nat) / (K as nat),
    decreases f.len(),
{
    if f.len() > 0 {
        let n = f.len() - 1;
        let g = f.drop_last();
        let x = f.last();
        assert(x == f[n]);
        lemma_pos_last(f);
        assert forall|j: int| 0 <= j < g.len() implies #[trigger] g[j].0 < x.0 && end(g[j]) <= x.0 by {
            assert(g[j] == f[j]);
            assert(end(f[j]) <= f[n].0);
        }
        if x.0 >= hi {
            assert forall|k: nat| lo <= k < hi implies #[trigger] pos(g).contains(k) by {
                assert(pos(f).contains(k));
            }
            assert forall|j: int| 0 <= j < g.len() && lo <= #[trigger] g[j].0 < hi implies end(g[j]) <= hi by {
                assert(g[j] == f[j]);
            }
            lemma_nch_tight(g, lo, hi);
        } else if x.0 <= lo {
            lemma_nch_out(g, lo, hi);
        } else {
            lemma_nch_fol(f, lo);
            assert forall|k: nat| lo <= k < x.0 implies #[trigger] pos(g).contains(k) by {
                assert(pos(f).contains(k));
            }
            lemma_nch_tight(g, lo, x.0);
            lemma_nch_hi(g, lo, x.0, hi);
            lemma_div_k((x.0 - lo) as nat, (hi - lo) as nat);
        }
    }
}

/// `[lo, hi)` held: at most `2 + (hi − lo)/K` chunks start there (D7(c), the follower rule).
pub(super) proof fn lemma_nch_held(f: Seq<(nat, Seq<u8>)>, lo: nat, hi: nat)
    requires
        lo <= hi,
        ok(f),
        forall|k: nat| lo <= k < hi ==> #[trigger] pos(f).contains(k),
    ensures
        nch(f, lo, hi) <= 2 + ((hi - lo) as nat) / (K as nat),
    decreases f.len(),
{
    if f.len() > 0 {
        let n = f.len() - 1;
        let g = f.drop_last();
        let x = f.last();
        assert(x == f[n]);
        lemma_pos_last(f);
        assert forall|j: int| 0 <= j < g.len() implies #[trigger] g[j].0 < x.0 && end(g[j]) <= x.0 by {
            assert(g[j] == f[j]);
            assert(end(f[j]) <= f[n].0);
        }
        if x.0 >= hi {
            assert forall|k: nat| lo <= k < hi implies #[trigger] pos(g).contains(k) by {
                assert(pos(f).contains(k));
            }
            lemma_nch_held(g, lo, hi);
        } else if x.0 <= lo {
            lemma_nch_out(g, lo, hi);
        } else {
            assert forall|k: nat| lo <= k < x.0 implies #[trigger] pos(g).contains(k) by {
                assert(pos(f).contains(k));
            }
            lemma_nch_tight(g, lo, x.0);
            lemma_nch_hi(g, lo, x.0, hi);
            vstd::arithmetic::div_mod::lemma_div_is_ordered((x.0 - lo) as int, (hi - lo) as int, K as int);
        }
    }
}

/// `M` for `[e, r]` counts no more than the chunks starting in `[p, r)`, for `p <= e` and no chunk starting at `r`.
pub(super) proof fn lemma_nm_nch(f: Seq<(nat, Seq<u8>)>, p: nat, e: nat, r: nat)
    requires
        p <= e,
        forall|j: int| 0 <= j < f.len() ==> #[trigger] f[j].0 != r,
    ensures
        nm(f, e, r) <= nch(f, p, r),
    decreases f.len(),
{
    if f.len() > 0 {
        let g = f.drop_last();
        assert forall|j: int| 0 <= j < g.len() implies #[trigger] g[j].0 != r by {
            assert(g[j] == f[j]);
        }
        lemma_nm_nch(g, p, e, r);
        assert(f.last() == f[f.len() - 1]);
    }
}

/// `vis` grows with `e` (from `s` up).
pub(super) proof fn lemma_vis_mono(t: Tree<CapVec<u8>>, s: u64, e1: u64, e2: u64)
    requires
        s <= e1 <= e2,
    ensures
        vis(t, s, e1) <= vis(t, s, e2),
    decreases t,
{
    if let Some(b) = t {
        lemma_vis_mono(b.left, s, e1, e2);
        lemma_vis_mono(b.right, s, e1, e2);
    }
}

/// Every chunk starting at or past `s` ends by `r` or starts past it.
#[verifier::opaque]
pub(super) open spec fn past(f: Seq<(nat, Seq<u8>)>, s: nat, r: nat) -> bool {
    forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s ==> end(f[j]) <= r || f[j].0 > r
}

/// Every chunk starting at or past `s` ends by `r`.
#[verifier::opaque]
pub(super) open spec fn upto(f: Seq<(nat, Seq<u8>)>, s: nat, r: nat) -> bool {
    forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s ==> end(f[j]) <= r
}

/// Every chunk starting at or past `s` starts at or past `c`.
#[verifier::opaque]
pub(super) open spec fn fresh(f: Seq<(nat, Seq<u8>)>, s: nat, c: nat) -> bool {
    forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s ==> f[j].0 >= c
}

/// `[c, r)` is held.
#[verifier::opaque]
pub(super) open spec fn held_in(f: Seq<(nat, Seq<u8>)>, c: nat, r: nat) -> bool {
    forall|k: nat| c <= k < r ==> #[trigger] pos(f).contains(k)
}

/// A node's chunks `l + [x] + r` and its parts.
pub(super) proof fn lemma_rn_node(t: Tree<CapVec<u8>>)
    requires
        crate::avl::wf(t),
        t is Some,
        ok(mp(seq(t))),
    ensures
        ({
            let b = t->0;
            let (l, r) = (mp(seq(b.left)), mp(seq(b.right)));
            let x = (b.key as nat, b.val@);
            &&& mp(seq(t)) == l + seq![x] + r
            &&& crate::avl::wf(b.left) && crate::avl::wf(b.right)
            &&& ok(l) && ok(r)
            &&& 0 < x.1.len() && end(x) <= VARINT_MAX
        }),
{
    let b = t->0;
    let (l, r) = (mp(seq(b.left)), mp(seq(b.right)));
    let x = (b.key as nat, b.val@);
    lemma_mp_node(t);
    assert(crate::avl::wf(b.left) && crate::avl::wf(b.right));
    lemma_ok_split(l + seq![x], r);
    lemma_ok_split(l, seq![x]);
    assert(seq![x][0] == x);
}

/// The order facts of `l + [x] + r`, its positions and its last chunk.
pub(super) proof fn lemma_rn_parts(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>)
    requires
        ok(l + seq![x] + r),
    ensures
        0 < x.1.len(),
        forall|j: int| 0 <= j < l.len() ==> #[trigger] end(l[j]) <= x.0 && l[j].0 < x.0,
        forall|j: int| 0 <= j < r.len() ==> #[trigger] r[j].0 >= end(x),
        forall|k: nat| #[trigger] pos(l + seq![x] + r).contains(k) <==> pos(l).contains(k) || (x.0 <= k < end(x))
            || pos(r).contains(k),
        (l + seq![x] + r).last() == (if r.len() > 0 { r.last() } else { x }),
        l.len() > 0 ==> l.last() == l[l.len() - 1],
{
    let f = l + seq![x] + r;
    let n = l.len() as int;
    assert(f[n] == x);
    assert forall|j: int| 0 <= j < l.len() implies #[trigger] end(l[j]) <= x.0 && l[j].0 < x.0 by {
        assert(f[j] == l[j]);
    }
    assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j].0 >= end(x) by {
        assert(f[n + 1 + j] == r[j]);
    }
    lemma_pos_cat(l + seq![x], r);
    lemma_pos_cat(l, seq![x]);
    assert forall|k: nat| #[trigger] pos(seq![x]).contains(k) <==> x.0 <= k < end(x) by {
        if x.0 <= k < end(x) {
            assert(inf(seq![x], 0, k));
        }
    }
    if r.len() > 0 {
        assert(f.last() == r.last());
    }
}

/// `walk_run` on an empty tree.
pub(super) proof fn lemma_rn_empty(f: Seq<(nat, Seq<u8>)>, s: nat, c: nat)
    requires
        f.len() == 0,
    ensures
        held_in(f, c, c),
        past(f, s, c),
        upto(f, s, c),
{
    reveal(held_in);
    reveal(past);
    reveal(upto);
}

/// What `fresh` of a node gives its parts.
pub(super) proof fn lemma_rn_fresh(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>, s: nat, c: nat)
    requires
        ok(l + seq![x] + r),
        fresh(l + seq![x] + r, s, c),
    ensures
        fresh(l, s, c),
        x.0 < s ==> fresh(r, s, c),
        x.0 >= s ==> x.0 >= c,
        fresh(r, s, end(x)),
        x.0 <= s ==> held_in(l, c, c) && past(l, s, c) && upto(l, s, c),
{
    reveal(fresh);
    reveal(held_in);
    reveal(past);
    reveal(upto);
    let f = l + seq![x] + r;
    let n = l.len() as int;
    lemma_rn_parts(l, x, r);
    assert(f[n] == x);
    assert forall|j: int| 0 <= j < l.len() && #[trigger] l[j].0 >= s implies l[j].0 >= c by {
        assert(f[j] == l[j]);
    }
    if x.0 < s {
        assert forall|j: int| 0 <= j < r.len() && #[trigger] r[j].0 >= s implies r[j].0 >= c by {
            assert(f[n + 1 + j] == r[j]);
        }
    }
}

/// `walk_run` past a node whose key is below `s`: the right part's result is the node's.
pub(super) proof fn lemma_rn_skip(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>, s: nat, c: nat, c3: nat, d3: bool)
    requires
        ok(l + seq![x] + r),
        x.0 < s,
        held_in(r, c, c3),
        past(r, s, c3),
        !d3 ==> upto(r, s, c3),
        d3 ==> r.len() > 0 && r.last().0 > c3,
    ensures
        held_in(l + seq![x] + r, c, c3),
        past(l + seq![x] + r, s, c3),
        !d3 ==> upto(l + seq![x] + r, s, c3),
        d3 ==> (l + seq![x] + r).len() > 0 && (l + seq![x] + r).last().0 > c3,
{
    reveal(held_in);
    reveal(past);
    reveal(upto);
    let f = l + seq![x] + r;
    let n = l.len() as int;
    lemma_rn_parts(l, x, r);
    assert forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s implies end(f[j]) <= c3 || f[j].0 > c3 by {
        if j < n {
            assert(f[j] == l[j]);
        } else if j > n {
            assert(f[j] == r[j - n - 1]);
        }
    }
    if !d3 {
        assert forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s implies end(f[j]) <= c3 by {
            if j < n {
                assert(f[j] == l[j]);
            } else if j > n {
                assert(f[j] == r[j - n - 1]);
            }
        }
    }
}

/// After the left part, the bytes reached `c1` at most the node's key.
pub(super) proof fn lemma_rn_c1(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>, c: nat, c1: nat)
    requires
        ok(l + seq![x] + r),
        held_in(l, c, c1),
        x.0 >= c,
    ensures
        c1 <= x.0,
{
    reveal(held_in);
    lemma_rn_parts(l, x, r);
    if c1 > x.0 {
        assert(pos(l).contains(x.0));
        let j = choose|j: int| inf(l, j, x.0);
        assert(end(l[j]) <= x.0);
    }
}

/// `walk_run` stopping at a node: the left part ended at `c1`, below the node's key.
pub(super) proof fn lemma_rn_stop(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>, s: nat, c: nat, c1: nat, d1: bool)
    requires
        ok(l + seq![x] + r),
        c1 <= x.0,
        d1 ==> l.len() > 0 && l.last().0 > c1,
        !d1 ==> x.0 != c1,
        held_in(l, c, c1),
        past(l, s, c1),
    ensures
        x.0 > c1,
        held_in(l + seq![x] + r, c, c1),
        past(l + seq![x] + r, s, c1),
        (l + seq![x] + r).len() > 0 && (l + seq![x] + r).last().0 > c1,
{
    reveal(held_in);
    reveal(past);
    let f = l + seq![x] + r;
    let n = l.len() as int;
    lemma_rn_parts(l, x, r);
    if d1 {
        assert(end(l[l.len() - 1]) <= x.0);
    }
    assert(x.0 > c1);
    assert forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s implies end(f[j]) <= c1 || f[j].0 > c1 by {
        if j < n {
            assert(f[j] == l[j]);
        } else if j > n {
            assert(f[j] == r[j - n - 1]);
        }
    }
    if r.len() > 0 {
        assert(r.last() == r[r.len() - 1]);
    }
}

/// `walk_run` through a node starting at `c1`, the right part walked from its end to `c3`.
pub(super) proof fn lemma_rn_go(
    l: Seq<(nat, Seq<u8>)>,
    x: (nat, Seq<u8>),
    r: Seq<(nat, Seq<u8>)>,
    s: nat,
    c: nat,
    c1: nat,
    c3: nat,
    d3: bool,
)
    requires
        ok(l + seq![x] + r),
        x.0 == c1,
        x.0 >= s,
        end(x) <= c3,
        held_in(l, c, c1),
        upto(l, s, c1),
        held_in(r, end(x), c3),
        past(r, s, c3),
        !d3 ==> upto(r, s, c3),
        d3 ==> r.len() > 0 && r.last().0 > c3,
    ensures
        held_in(l + seq![x] + r, c, c3),
        past(l + seq![x] + r, s, c3),
        !d3 ==> upto(l + seq![x] + r, s, c3),
        d3 ==> (l + seq![x] + r).len() > 0 && (l + seq![x] + r).last().0 > c3,
{
    reveal(held_in);
    reveal(past);
    reveal(upto);
    let f = l + seq![x] + r;
    let n = l.len() as int;
    lemma_rn_parts(l, x, r);
    assert(f[n] == x);
    assert forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s implies end(f[j]) <= c3 || f[j].0 > c3 by {
        if j < n {
            assert(f[j] == l[j]);
        } else if j > n {
            assert(f[j] == r[j - n - 1]);
        }
    }
    if !d3 {
        assert forall|j: int| 0 <= j < f.len() && #[trigger] f[j].0 >= s implies end(f[j]) <= c3 by {
            if j < n {
                assert(f[j] == l[j]);
            } else if j > n {
                assert(f[j] == r[j - n - 1]);
            }
        }
    }
}

} // verus!
