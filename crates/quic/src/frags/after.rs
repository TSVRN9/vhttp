#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use vstd::prelude::*;

verus! {

broadcast use vstd::set_lib::range_set_properties;

impl Frags {
    /// The end of the last chunk starting below `s` (`pre`), and `get_le`'s cost.
    pub(super) fn pred(&self, s: u64) -> (r: (Option<u64>, Ghost<nat>))
        requires
            self.wf(),
        ensures
            pi(r.0) == pre(self.fs(), s as nat),
            r.1@ <= ht(self.t) + 1,
    {
        let ghost f = self.fs();
        if s == 0 {
            proof {
                lemma_pre_none(f, 0);
            }
            return (None, Ghost(0));
        }
        let (g, Ghost(c)) = get_le(&self.t, s - 1);
        match g {
            Some((k, v)) => {
                proof {
                    let i = choose|i: int| #[trigger] last_le(seq(self.t), (s - 1) as u64, i, k, *v);
                    assert(f[i] == (k as nat, v@));
                    assert forall|j: int| i < j < f.len() implies #[trigger] f[j].0 >= s by {
                        assert(f[j].0 == seq(self.t)[j].0);
                    }
                    lemma_pre_at(f, s as nat, i);
                }
                (Some(k + v.len() as u64), Ghost(c))
            },
            None => {
                proof {
                    assert forall|j: int| 0 <= j < f.len() implies #[trigger] f[j].0 >= s by {
                        assert(f[j].0 == seq(self.t)[j].0);
                    }
                    lemma_pre_none(f, s as nat);
                }
                (None, Ghost(c))
            },
        }
    }

    /// The `(held, count)` that `insert(lo, off, data)` would give, `self` unchanged, and the walk's cost.
    pub(super) fn after_insert_w(&self, lo: u64, off: u64, data: &[u8]) -> (r: ((u64, usize), Ghost<nat>))
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            r.0.0 == put(self.view(), lo as nat, off as nat, data@).dom().len(),
            r.0.1 == runs(put(self.view(), lo as nat, off as nat, data@).dom()),
            r.1@ <= c_walk() * (2 * (ht(self.t) + 1) + self.m_len(lo, off, data@) + 2),
    {
        let ghost mut work: nat = 1;
        let ghost f = self.fs();
        let s = if lo >= off { lo } else { off };
        let e = off + data.len() as u64;
        if s >= e {
            proof {
                assert(put(self.view(), lo as nat, off as nat, data@).dom() =~= self.view().dom());
            }
            return ((self.held, self.count), Ghost(work));
        }
        let (pe, Ghost(c0)) = self.pred(s);
        proof {
            work = work + c0;
            self.lemma_counts(s as nat, e as nat);
        }
        let (cov, hd, _p, Ghost(c1)) = walk(&self.t, s, e, pe);
        let ov: u64 = match pe {
            Some(x) => if x > s {
                (if x < e {
                    x
                } else {
                    e
                }) - s
            } else {
                0
            },
            None => 0,
        };
        let nx: usize = match pe {
            Some(x) => if x >= s {
                0
            } else {
                1
            },
            None => 1,
        };
        proof {
            work = work + c1;
            assert(c1 <= 2 * self.m_len(lo, off, data@) + 2 * ht(self.t) + 2);
            assert(work <= 2 * (2 * (ht(self.t) + 1) + self.m_len(lo, off, data@) + 2));
            assert(put(self.view(), lo as nat, off as nat, data@).dom() =~= pos(f) + Set::range(s as nat, e as nat));
        }
        ((self.held + ((e - s) - ov - cov), self.count - hd + nx), Ghost(work))
    }

    /// `lemma_after` on the store, with the walk's preconditions.
    pub(super) proof fn lemma_counts(&self, s: nat, e: nat)
        requires
            self.wf(),
            s < e <= VARINT_MAX,
        ensures
            ({
                let f = self.fs();
                let p = pre(f, s);
                &&& clip(p, s, e) + cvf(f, s, e) <= e - s
                &&& (pos(f) + Set::range(s, e)).len() + clip(p, s, e) + cvf(f, s, e) == self.held + (e - s)
                &&& hds(f, s, e, p) <= self.count
                &&& runs(pos(f) + Set::range(s, e)) + hds(f, s, e, p) == self.count + if p >= s {
                    0nat
                } else {
                    1nat
                }
                &&& self.held <= VARINT_MAX
                &&& self.count <= VARINT_MAX
                &&& eok(f)
            }),
    {
        let f = self.fs();
        lemma_after(f, s, e);
        vstd::set_lib::lemma_len_subset(pos(f), Set::range(0, VARINT_MAX as nat));
        lemma_runs_le_len(pos(f));
        assert(self.view().dom() =~= pos(f));
        assert forall|i: int| 0 <= i < f.len() implies #[trigger] end(f[i]) <= VARINT_MAX by {}
    }

    /// `after_insert` with its cost at the tree's height cap (126), for callers composing it (9b2 Task 10d):
    /// `2 · (2 · 127 + d + 3)`.
    pub fn after_insert_c(&self, lo: u64, off: u64, data: &[u8]) -> (r: ((u64, usize), Ghost<nat>))
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            r.0.0 == put(self.view(), lo as nat, off as nat, data@).dom().len(),
            r.0.1 == runs(put(self.view(), lo as nat, off as nat, data@).dom()),
            r.1@ <= 2 * data@.len() + 514,
    {
        let (r, Ghost(c)) = self.after_insert_w(lo, off, data);
        proof {
            self.lemma_m_le(lo, off, data@);
            lemma_ht_le(self.t);
            assert(c <= c_walk() * (2 * (ht(self.t) + 1) + data@.len() + 3));
        }
        (r, Ghost(c))
    }

    /// The `(held, count)` that `insert(lo, off, data)` would give, `self` unchanged.
    pub fn after_insert(&self, lo: u64, off: u64, data: &[u8]) -> (r: (u64, usize))
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
        ensures
            r.0 == put(self.view(), lo as nat, off as nat, data@).dom().len(),
            r.1 == runs(put(self.view(), lo as nat, off as nat, data@).dom()),
    {
        let (r, Ghost(c)) = self.after_insert_w(lo, off, data);
        proof {
            self.lemma_m_le(lo, off, data@);
            assert(c <= c_walk() * (2 * (ht(self.t) + 1) + data@.len() + 3));
        }
        r
    }
}

/// `walk_run`'s result and the calls it makes, one per node it visits and one per empty child it reaches: its cost, exactly.
pub(super) open spec fn run_walk(t: Tree<CapVec<u8>>, s: u64, c: nat) -> (nat, bool, nat)
    decreases t,
{
    match t {
        None => (c, false, 1),
        Some(b) => if b.key < s {
            let r = run_walk(b.right, s, c);
            (r.0, r.1, 1 + r.2)
        } else {
            let l = if b.key > s {
                run_walk(b.left, s, c)
            } else {
                (c, false, 0)
            };
            if l.1 || b.key != l.0 {
                (l.0, true, 1 + l.2)
            } else {
                let r = run_walk(b.right, s, b.key as nat + b.val@.len());
                (r.0, r.1, 1 + l.2 + r.2)
            }
        },
    }
}

/// The in-order walk from `c` (no chunk at or past `s` starts below `c`) through the chunks starting where the bytes
/// so far end: their end `r`, and whether a chunk past `r` was met (the walk stops there). It enters a subtree only
/// if it can hold a key in `[s, r]`, so it costs at most `vis(t, s, r)`.
pub(super) fn walk_run(t: &Tree<CapVec<u8>>, s: u64, c: u64) -> (r: (u64, bool, Ghost<nat>))
    requires
        crate::avl::wf(*t),
        ok(mp(seq(*t))),
        s <= c <= VARINT_MAX,
        fresh(mp(seq(*t)), s as nat, c as nat),
    ensures
        c <= r.0 <= VARINT_MAX,
        held_in(mp(seq(*t)), c as nat, r.0 as nat),
        past(mp(seq(*t)), s as nat, r.0 as nat),
        !r.1 ==> upto(mp(seq(*t)), s as nat, r.0 as nat),
        r.1 ==> mp(seq(*t)).len() > 0 && mp(seq(*t)).last().0 > r.0,
        r.2@ <= vis(*t, s, r.0),
        (r.0 as nat, r.1, r.2@) == run_walk(*t, s, c as nat),
    decreases *t,
{
    let ghost mut work: nat = 1;
    match t {
        None => {
            proof {
                lemma_rn_empty(mp(seq(*t)), s as nat, c as nat);
            }
            (c, false, Ghost(work))
        },
        Some(b) => {
            let ghost (l, rr) = (mp(seq(b.left)), mp(seq(b.right)));
            let ghost x = (b.key as nat, b.val@);
            proof {
                lemma_rn_node(*t);
                lemma_rn_fresh(l, x, rr, s as nat, c as nat);
            }
            if b.key < s {
                let (c3, d3, Ghost(w3)) = walk_run(&b.right, s, c);
                proof {
                    lemma_rn_skip(l, x, rr, s as nat, c as nat, c3 as nat, d3);
                    work = work + w3;
                }
                return (c3, d3, Ghost(work));
            }
            let (c1, d1, Ghost(w1)) = if b.key > s {
                walk_run(&b.left, s, c)
            } else {
                (c, false, Ghost(0))
            };
            proof {
                lemma_rn_c1(l, x, rr, c as nat, c1 as nat);
                work = work + w1;
            }
            if d1 || b.key != c1 {
                proof {
                    lemma_rn_stop(l, x, rr, s as nat, c as nat, c1 as nat, d1);
                }
                return (c1, true, Ghost(work));
            }
            let c2 = b.key + b.val.len() as u64;
            let (c3, d3, Ghost(w3)) = walk_run(&b.right, s, c2);
            proof {
                lemma_rn_go(l, x, rr, s as nat, c as nat, c1 as nat, c3 as nat, d3);
                if b.key > s {
                    lemma_vis_mono(b.left, s, c1, c3);
                }
                work = work + w3;
            }
            (c3, d3, Ghost(work))
        },
    }
}

/// `run_end_w`'s cost constants: at most `c_re1() · (h + 1) + c_re2() · (chunks_in(p, r) + 1)`.
pub open spec fn c_re1() -> nat {
    3
}

pub open spec fn c_re2() -> nat {
    2
}

impl Frags {
    /// `run_end`, and its cost: a lookup for the chunk holding `p`, then the walk on from its end.
    pub fn run_end_w(&self, p: u64) -> (r: (u64, Ghost<nat>))
        requires
            self.wf(),
            p <= VARINT_MAX,
        ensures
            p <= r.0 <= VARINT_MAX,
            forall|k: nat| p <= k < r.0 ==> #[trigger] self.view().contains_key(k),
            !self.view().contains_key(r.0 as nat),
            r.1@ <= c_re1() * (self.tree_ht() + 1) + c_re2() * (self.chunks_in(p as nat, r.0 as nat) + 1),
    {
        let ghost f = self.fs();
        let ghost mut work: nat = 1;
        proof {
            assert(self.view().dom() =~= pos(f));
            lemma_at_ok(f);
        }
        let (g, Ghost(c)) = get_le(&self.t, p);
        proof {
            work = work + c;
            assert(c_get() == 1);
        }
        if let Some((k, v)) = g {
            let ghost i = choose|i: int| #[trigger] last_le(seq(self.t), p, i, k, *v);
            proof {
                assert(f[i] == (k as nat, v@));
                assert(end(f[i]) <= VARINT_MAX);
            }
            let e = k + v.len() as u64;
            if e > p {
                proof {
                    reveal(fresh);
                }
                let (r, _d, Ghost(w)) = walk_run(&self.t, e, e);
                proof {
                    work = work + w;
                    self.lemma_run_end_at(i, p as nat, e as nat, r as nat, w);
                }
                return (r, Ghost(work));
            }
            proof {
                self.lemma_run_end_none(Some(i), p as nat);
            }
            return (p, Ghost(work));
        }
        proof {
            self.lemma_run_end_none(None, p as nat);
            lemma_nch_out(f, p as nat, p as nat);
        }
        (p, Ghost(work))
    }

    /// `run_end_w` with no run at `p`: `p` is not held.
    pub(super) proof fn lemma_run_end_none(&self, i: Option<int>, p: nat)
        requires
            self.wf(),
            i is None ==> keys_gt(self.t, p as u64),
            i matches Some(i) ==> 0 <= i < self.fs().len() && self.fs()[i].0 <= p && end(self.fs()[i]) <= p && (forall|j: int|
                i < j < seq(self.t).len() ==> #[trigger] seq(self.t)[j].0 > p),
        ensures
            !self.view().contains_key(p),
            self.chunks_in(p, p) == 0,
    {
        let f = self.fs();
        assert(self.view().dom() =~= pos(f));
        lemma_nch_out(f, p, p);
        if pos(f).contains(p) {
            let j = choose|j: int| inf(f, j, p);
            assert(f[j].0 == seq(self.t)[j].0);
            if let Some(i) = i {
                if j < i {
                    assert(end(f[j]) <= f[i].0);
                }
            }
        }
    }

    /// `run_end_w` after the walk from `e`, the end of chunk `i` (which holds `p`).
    pub(super) proof fn lemma_run_end_at(&self, i: int, p: nat, e: nat, r: nat, w: nat)
        requires
            self.wf(),
            0 <= i < self.fs().len(),
            self.fs()[i].0 <= p < e,
            e == end(self.fs()[i]),
            e <= r <= VARINT_MAX,
            held_in(self.fs(), e, r),
            past(self.fs(), e, r),
            w <= vis(self.t, e as u64, r as u64),
        ensures
            forall|k: nat| p <= k < r ==> #[trigger] self.view().contains_key(k),
            !self.view().contains_key(r),
            w <= 2 * (self.chunks_in(p, r) + 1) + 2 * ht(self.t),
    {
        reveal(held_in);
        reveal(past);
        let f = self.fs();
        assert(self.view().dom() =~= pos(f));
        assert forall|k: nat| p <= k < r implies #[trigger] pos(f).contains(k) by {
            if k < e {
                assert(inf(f, i, k));
            }
        }
        assert forall|j: int| 0 <= j < f.len() implies #[trigger] f[j].0 != r && (end(f[j]) <= r || f[j].0 > r) by {
            if j < i {
                assert(end(f[j]) <= f[i].0);
            } else if j > i {
                assert(end(f[i]) <= f[j].0);
            }
        }
        if pos(f).contains(r) {
            let j = choose|j: int| inf(f, j, r);
            assert(end(f[j]) <= r || f[j].0 > r);
        }
        lemma_vis(self.t, e as u64, r as u64);
        lemma_nm_nch(f, p, e, r);
    }

    /// The end of the run holding or starting at `p` (`p` itself if no chunk holds it).
    pub fn run_end(&self, p: u64) -> (r: u64)
        requires
            self.wf(),
            p <= VARINT_MAX,
        ensures
            p <= r <= VARINT_MAX,
            forall|k: nat| p <= k < r ==> #[trigger] self.view().contains_key(k),
            !self.view().contains_key(r as nat),
    {
        let (r, Ghost(c)) = self.run_end_w(p);
        proof {
            assert(c <= c_re1() * (self.tree_ht() + 1) + c_re2() * (self.chunks_in(p as nat, r as nat) + 1));
        }
        r
    }
}

// ---- The budget forms (FD-7 T17, L-QB): twins of the cost carriers above, ticking a `Budget` in place of the `Ghost<nat>`.

/// `walk_run`'s facts at a limit `lim` that is not held (`c <= lim`): the walk ends by it, and a node reached at its end
/// starts below it and ends by it.
proof fn lemma_rn_lim(l: Seq<(nat, Seq<u8>)>, x: (nat, Seq<u8>), r: Seq<(nat, Seq<u8>)>, c: nat, lim: nat)
    requires
        ok(l + seq![x] + r),
        !pos(l + seq![x] + r).contains(lim),
        c <= lim,
    ensures
        !pos(l).contains(lim),
        !pos(r).contains(lim),
        forall|c1: nat| held_in(l, c, c1) ==> c1 <= lim,
        x.0 <= lim ==> end(x) <= lim && x.0 < lim,
{
    reveal(held_in);
    lemma_rn_parts(l, x, r);
    assert forall|c1: nat| held_in(l, c, c1) implies c1 <= lim by {
        if c1 > lim {
            assert(pos(l).contains(lim));
        }
    }
}

/// `walk_run` on the budget, to a limit `lim` that is not held: `vis(t, s, lim)` covers it, since the walk ends by `lim`.
pub(super) fn walk_run_b(t: &Tree<CapVec<u8>>, s: u64, c: u64, Ghost(lim): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>) -> (r: (u64, bool))
    requires
        crate::avl::wf(*t),
        ok(mp(seq(*t))),
        s <= c <= VARINT_MAX,
        fresh(mp(seq(*t)), s as nat, c as nat),
        c <= lim <= VARINT_MAX,
        !pos(mp(seq(*t))).contains(lim as nat),
        old(bud).n() >= vis(*t, s, lim),
    ensures
        final(bud).asked() <= old(bud).asked(),
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        c <= r.0 <= lim,
        held_in(mp(seq(*t)), c as nat, r.0 as nat),
        past(mp(seq(*t)), s as nat, r.0 as nat),
        !r.1 ==> upto(mp(seq(*t)), s as nat, r.0 as nat),
        r.1 ==> mp(seq(*t)).len() > 0 && mp(seq(*t)).last().0 > r.0,
        old(bud).n() - final(bud).n() <= vis(*t, s, r.0),
        (r.0 as nat, r.1, (old(bud).n() - final(bud).n()) as nat) == run_walk(*t, s, c as nat),
        final(bud).n() < old(bud).n(),
    decreases old(bud).n(),
{
    proof {
        lemma_ask_sizes();
    }
    tick(Tracked(bud), 1);
    let ghost n0 = bud.n();
    match t {
        None => {
            proof {
                lemma_rn_empty(mp(seq(*t)), s as nat, c as nat);
            }
            (c, false)
        },
        Some(b) => {
            let ghost (l, rr) = (mp(seq(b.left)), mp(seq(b.right)));
            let ghost x = (b.key as nat, b.val@);
            proof {
                lemma_rn_node(*t);
                lemma_rn_fresh(l, x, rr, s as nat, c as nat);
                lemma_rn_lim(l, x, rr, c as nat, lim as nat);
            }
            if b.key < s {
                let (c3, d3) = walk_run_b(&b.right, s, c, Ghost(lim), Tracked(bud));
                proof {
                    lemma_rn_skip(l, x, rr, s as nat, c as nat, c3 as nat, d3);
                }
                return (c3, d3);
            }
            let (c1, d1) = if b.key > s {
                walk_run_b(&b.left, s, c, Ghost(lim), Tracked(bud))
            } else {
                (c, false)
            };
            proof {
                lemma_rn_c1(l, x, rr, c as nat, c1 as nat);
                if b.key > s {
                    lemma_vis_mono(b.left, s, c1, lim);
                }
            }
            if d1 || b.key != c1 {
                proof {
                    lemma_rn_stop(l, x, rr, s as nat, c as nat, c1 as nat, d1);
                }
                return (c1, true);
            }
            let c2 = b.key + b.val.len() as u64;
            let (c3, d3) = walk_run_b(&b.right, s, c2, Ghost(lim), Tracked(bud));
            proof {
                lemma_rn_go(l, x, rr, s as nat, c as nat, c1 as nat, c3 as nat, d3);
                if b.key > s {
                    lemma_vis_mono(b.left, s, c1, c3);
                }
            }
            (c3, d3)
        },
    }
}


/// `r` is the first position at or past `p` that is not held.
pub open spec fn is_gap(m: Map<nat, u8>, p: nat, r: nat) -> bool {
    p <= r && (forall|k: nat| p <= k < r ==> #[trigger] m.contains_key(k)) && !m.contains_key(r)
}

/// The first position at or past `p` that is not held (what `run_end_w` finds), which bounds its cost without reading
/// its output.
pub closed spec fn gap_of(m: Map<nat, u8>, p: nat) -> nat {
    choose|r: nat| #[trigger] is_gap(m, p, r)
}

/// A position not held, at or past `p`, exists below `hi` if one does at `hi`.
#[verifier::spinoff_prover]
proof fn lemma_gap_ex(m: Map<nat, u8>, p: nat, hi: nat)
    requires
        p <= hi,
        !m.contains_key(hi),
    ensures
        exists|r: nat| #[trigger] is_gap(m, p, r),
    decreases hi - p,
{
    if m.contains_key(p) {
        lemma_gap_ex(m, p + 1, hi);
        let r = choose|r: nat| #[trigger] is_gap(m, p + 1, r);
        assert(is_gap(m, p, r)) by {
            assert forall|k: nat| p <= k < r implies #[trigger] m.contains_key(k) by {
                if k > p {
                    assert(p + 1 <= k < r);
                }
            }
        }
    } else {
        assert(is_gap(m, p, p));
    }
}

impl Frags {
    /// `gap_of` on the store: `[p, gap)` is held and `gap` is not, so `gap` is where `run_end_w` ends.
    pub proof fn lemma_gap(&self, p: nat)
        requires
            self.wf(),
            p <= VARINT_MAX,
        ensures
            p <= gap_of(self.view(), p) <= VARINT_MAX,
            forall|k: nat| p <= k < gap_of(self.view(), p) ==> #[trigger] self.view().contains_key(k),
            !self.view().contains_key(gap_of(self.view(), p)),
    {
        assert(self.view().dom() =~= pos(self.fs()));
        assert(!self.view().contains_key(VARINT_MAX as nat));
        lemma_gap_ex(self.view(), p, VARINT_MAX as nat);
        let g = gap_of(self.view(), p);
        assert(is_gap(self.view(), p, g));
        if g > VARINT_MAX {
            assert(self.view().contains_key(VARINT_MAX as nat));
        }
    }

    /// `pred` on the budget.
    pub(super) fn pred_b(&self, s: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            old(bud).n() >= ht(self.t) + 1,
        ensures
            final(bud).asked() <= old(bud).asked(),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            pi(r) == pre(self.fs(), s as nat),
            old(bud).n() - final(bud).n() <= ht(self.t) + 1,
    {
        proof {
            lemma_ask_sizes();
        }
        let ghost f = self.fs();
        if s == 0 {
            proof {
                lemma_pre_none(f, 0);
            }
            return None;
        }
        proof {
            assert(c_get() == 1);
        }
        let g = get_le_b(&self.t, s - 1, Tracked(bud));
        match g {
            Some((k, v)) => {
                proof {
                    let i = choose|i: int| #[trigger] last_le(seq(self.t), (s - 1) as u64, i, k, *v);
                    assert(f[i] == (k as nat, v@));
                    assert forall|j: int| i < j < f.len() implies #[trigger] f[j].0 >= s by {
                        assert(f[j].0 == seq(self.t)[j].0);
                    }
                    lemma_pre_at(f, s as nat, i);
                }
                Some(k + v.len() as u64)
            },
            None => {
                proof {
                    assert forall|j: int| 0 <= j < f.len() implies #[trigger] f[j].0 >= s by {
                        assert(f[j].0 == seq(self.t)[j].0);
                    }
                    lemma_pre_none(f, s as nat);
                }
                None
            },
        }
    }

    /// `after_insert_w` on the budget.
    pub(super) fn after_insert_w_b(&self, lo: u64, off: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (u64, usize))
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
            old(bud).n() >= c_walk() * (2 * (ht(self.t) + 1) + self.m_len(lo, off, data@) + 2),
        ensures
            final(bud).asked() <= old(bud).asked(),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            r.0 == put(self.view(), lo as nat, off as nat, data@).dom().len(),
            r.1 == runs(put(self.view(), lo as nat, off as nat, data@).dom()),
            old(bud).n() - final(bud).n() <= c_walk() * (2 * (ht(self.t) + 1) + self.m_len(lo, off, data@) + 2),
    {
        proof {
            lemma_ask_sizes();
        }
        tick(Tracked(bud), 1);
        let ghost f = self.fs();
        let s = if lo >= off { lo } else { off };
        let e = off + data.len() as u64;
        if s >= e {
            proof {
                assert(put(self.view(), lo as nat, off as nat, data@).dom() =~= self.view().dom());
            }
            return (self.held, self.count);
        }
        let pe = self.pred_b(s, Tracked(bud));
        proof {
            self.lemma_counts(s as nat, e as nat);
            lemma_vis(self.t, s, e);
        }
        let (cov, hd, _p) = walk_b(&self.t, s, e, pe, Tracked(bud));
        let ov: u64 = match pe {
            Some(x) => if x > s {
                (if x < e {
                    x
                } else {
                    e
                }) - s
            } else {
                0
            },
            None => 0,
        };
        let nx: usize = match pe {
            Some(x) => if x >= s {
                0
            } else {
                1
            },
            None => 1,
        };
        proof {
            assert(put(self.view(), lo as nat, off as nat, data@).dom() =~= pos(f) + Set::range(s as nat, e as nat));
        }
        (self.held + ((e - s) - ov - cov), self.count - hd + nx)
    }

    /// `after_insert_c` on the budget.
    pub fn after_insert_c_b(&self, lo: u64, off: u64, data: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (u64, usize))
        requires
            self.wf(),
            off + data@.len() <= VARINT_MAX,
            old(bud).n() >= 2 * data@.len() + 514,
        ensures
            final(bud).asked() <= old(bud).asked(),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            r.0 == put(self.view(), lo as nat, off as nat, data@).dom().len(),
            r.1 == runs(put(self.view(), lo as nat, off as nat, data@).dom()),
            old(bud).n() - final(bud).n() <= 2 * data@.len() + 514,
    {
        proof {
            lemma_ask_sizes();
        }
        proof {
            self.lemma_m_le(lo, off, data@);
            lemma_ht_le(self.t);
            assert(c_walk() == 2);
            assert(2 * (2 * (ht(self.t) + 1) + self.m_len(lo, off, data@) + 2) <= 2 * data@.len() + 514);
        }
        self.after_insert_w_b(lo, off, data, Tracked(bud))
    }

    /// `run_end_w` on the budget. The cost bound that reads the result (`chunks_in(p, r)`) can't be the requires, so the
    /// requires states it at `gap_of`, the result itself (`r == gap_of(view, p)`), which the caller reads off the store.
    pub fn run_end_w_b(&self, p: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            p <= VARINT_MAX,
            old(bud).n() >= c_re1() * (self.tree_ht() + 1) + c_re2() * (self.chunks_in(p as nat, gap_of(self.view(), p as nat)) + 1),
        ensures
            final(bud).asked() <= old(bud).asked(),
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            p <= r <= VARINT_MAX,
            forall|k: nat| p <= k < r ==> #[trigger] self.view().contains_key(k),
            !self.view().contains_key(r as nat),
            old(bud).n() - final(bud).n() <= c_re1() * (self.tree_ht() + 1) + c_re2() * (self.chunks_in(p as nat, r as nat) + 1),
    {
        proof {
            lemma_ask_sizes();
        }
        let ghost f = self.fs();
        let ghost lim = gap_of(self.view(), p as nat);
        tick(Tracked(bud), 1);
        proof {
            assert(self.view().dom() =~= pos(f));
            lemma_at_ok(f);
            self.lemma_gap(p as nat);
            assert(c_get() == 1);
        }
        let g = get_le_b(&self.t, p, Tracked(bud));
        if let Some((k, v)) = g {
            let ghost i = choose|i: int| #[trigger] last_le(seq(self.t), p, i, k, *v);
            proof {
                assert(f[i] == (k as nat, v@));
                assert(end(f[i]) <= VARINT_MAX);
            }
            let e = k + v.len() as u64;
            if e > p {
                proof {
                    reveal(fresh);
                    // `lim` is not held and `[p, e)` is, so the walk from `e` ends by `lim`
                    assert(forall|j: nat| p <= j < e ==> #[trigger] self.view().contains_key(j)) by {
                        assert forall|j: nat| p <= j < e implies #[trigger] self.view().contains_key(j) by {
                            assert(inf(f, i, j));
                        }
                    }
                    assert(e <= lim);
                    lemma_vis(self.t, e, lim as u64);
                    assert forall|j: int| 0 <= j < f.len() implies #[trigger] f[j].0 != lim by {
                        if f[j].0 == lim {
                            assert(inf(f, j, lim));
                        }
                    }
                    lemma_nm_nch(f, p as nat, e as nat, lim);
                }
                let (r, _d) = walk_run_b(&self.t, e, e, Ghost(lim as u64), Tracked(bud));
                proof {
                    let w = vis(self.t, e as u64, r as u64);
                    self.lemma_run_end_at(i, p as nat, e as nat, r as nat, w);
                }
                return r;
            }
            proof {
                self.lemma_run_end_none(Some(i), p as nat);
            }
            return p;
        }
        proof {
            self.lemma_run_end_none(None, p as nat);
            lemma_nch_out(f, p as nat, p as nat);
        }
        p
    }
}


} // verus!
