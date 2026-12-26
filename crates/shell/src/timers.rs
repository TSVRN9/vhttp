//! The timer index (design §9.2): each connection slot's earliest deadline, ordered by `(deadline, slot)`.
//! `earliest` is O(1); `set` and `remove` cost O(log n), ticked on the caller's budget (`tcost`).
//!
//! Ruling (F-SH3): an indexed binary heap over three fixed-length buffers, not a `byteq::avl` tree. The tree is keyed
//! by one `u64`, so it cannot order by `(deadline, slot)` without clamping deadlines (an inexact minimum), and every
//! insert would allocate a node (§6.6). The heap is exact, allocates once in `new` (boot), and `mem_len` is its
//! three lengths, `cap * 16` bytes. A slot is `< cap <= MAX_CONNS`; `pos[s]` is its heap index, `NONE` when it has no timer.
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{longs, words, Live};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backlog::unique_lt;

verus! {

/// `pos`'s mark for "no timer".
pub const NONE: u32 = 0xFFFF_FFFF;

/// The largest `cap` (index arithmetic `2i + 2` then fits any `usize`).
pub const MAX_CAP: usize = 0x3FFF_FFFF;

/// floor(log2 n), 0 for n <= 1.
pub open spec fn lg(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + lg(n / 2)
    }
}

/// What `set` and `remove` tick on an index holding `n` timers (one per level, plus the bookkeeping).
pub open spec fn tcost(n: nat) -> nat {
    lg(n + 1) + 2
}

pub proof fn lemma_lg_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        lg(a) <= lg(b),
    decreases b,
{
    if a >= 2 {
        lemma_lg_mono(a / 2, b / 2);
    }
}

/// `tcost` at the capacity bounds `tcost` at any count (`MAX_CONNS` is the caller's `cap`).
pub proof fn lemma_tcost_le_cap(n: nat, cap: nat)
    requires
        n <= cap,
    ensures
        tcost(n) <= tcost(cap),
{
    lemma_lg_mono(n + 1, cap + 1);
}

/// The children of `i` sit one level lower: `lg(c + 1) == lg(i + 1) + 1`.
proof fn lemma_lg_child(i: int, c: int)
    requires
        0 <= i,
        c == 2 * i + 1 || c == 2 * i + 2,
    ensures
        lg((c + 1) as nat) == lg((i + 1) as nat) + 1,
{
    assert((c + 1) / 2 == i + 1);
    assert(c + 1 >= 2);
}

/// Lexicographic `(deadline, slot)` order, non-strict.
pub open spec fn kle(a: (u64, u32), b: (u64, u32)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
}

proof fn lemma_kle_trans(a: (u64, u32), b: (u64, u32), c: (u64, u32))
    requires
        kle(a, b),
        kle(b, c),
    ensures
        kle(a, c),
{
}

pub struct TimerIndex {
    heap: Vec<u32>,
    pos: Vec<u32>,
    dl: Vec<u64>,
    n: usize,
}

impl TimerIndex {
    pub closed spec fn cap(&self) -> nat {
        self.heap@.len()
    }

    /// The slots holding a timer.
    pub closed spec fn count(&self) -> nat {
        self.n as nat
    }

    /// T7: the three buffers' bytes, fixed for life.
    pub closed spec fn mem_len(&self) -> nat {
        let TimerIndex { heap, pos, dl, n: _ } = *self;
        heap@.len() * 4 + pos@.len() * 4 + dl@.len() * 8
    }

    spec fn key(&self, i: int) -> (u64, u32) {
        (self.dl@[self.heap@[i] as int], self.heap@[i])
    }

    /// Everything but the heap order: lengths, and `heap` and `pos` inverse on the held slots.
    spec fn sound(&self) -> bool {
        &&& self.heap@.len() == self.pos@.len()
        &&& self.heap@.len() == self.dl@.len()
        &&& 0 < self.heap@.len() <= MAX_CAP
        &&& self.n <= self.heap@.len()
        &&& forall|i: int|
            0 <= i < self.n ==> (#[trigger] self.heap@[i]) < self.heap@.len() && self.pos@[self.heap@[i] as int]
                == i
        &&& forall|s: int|
            0 <= s < self.heap@.len() ==> (#[trigger] self.pos@[s]) == NONE || (self.pos@[s] < self.n
                && self.heap@[self.pos@[s] as int] == s)
    }

    /// Every parent-child pair is ordered but the pair ending at `x`.
    spec fn ord_ex(&self, x: int) -> bool {
        forall|c: int| 1 <= c < self.n && c != x ==> kle(#[trigger] self.key((c - 1) / 2), self.key(c))
    }

    /// The heap order: what `wf` adds to `sound`.
    spec fn ordered(&self) -> bool {
        forall|c: int| 1 <= c < self.n ==> kle(#[trigger] self.key((c - 1) / 2), self.key(c))
    }

    pub closed spec fn wf(&self) -> bool {
        self.sound() && self.ordered()
    }

    /// `sift_up`'s extra: the parent of `i` is below `i`'s children.
    spec fn up_extra(&self, i: int) -> bool {
        i > 0 ==> forall|c: int|
            1 <= c < self.n && (c - 1) / 2 == i ==> kle(self.key((i - 1) / 2), #[trigger] self.key(c))
    }

    /// Every pair is ordered but those from `i` to its children.
    spec fn ord_down(&self, i: int) -> bool {
        forall|c: int| 1 <= c < self.n && (c - 1) / 2 != i ==> kle(#[trigger] self.key((c - 1) / 2), self.key(c))
    }

    /// The timers: slot to deadline.
    pub closed spec fn view(&self) -> Map<u32, u64> {
        Map::new(
            Set::<u32>::range(0, self.heap@.len() as u32).filter(|s: u32| self.pos@[s as int] != NONE),
            |s: u32| self.dl@[s as int],
        )
    }

    /// Reserved at boot (§6.6): O(cap) once, never again.
    pub fn new(cap: usize, Tracked(lv): Tracked<&mut Live>) -> (r: TimerIndex)
        requires
            0 < cap <= MAX_CAP,
        ensures
            r.wf(),
            r.cap() == cap,
            r.count() == 0,
            r.mem_len() == cap * 16,
            forall|s: u32| !r.view().contains_key(s),
            within(*old(lv), *final(lv), 16 * cap, 16 * cap),
    {
        let r = TimerIndex { heap: words(0, cap, Tracked(lv)), pos: words(NONE, cap, Tracked(lv)), dl: longs(cap, Tracked(lv)), n: 0 };
        proof {
            assert(r.sound());
            assert(r.ordered());
        }
        r
    }

    /// The timers held are at most the capacity (each timer operation's cost bound, `tcost(cap)`).
    pub proof fn lemma_count_cap(&self)
        requires
            self.wf(),
        ensures
            self.count() <= self.cap(),
    {
    }

    /// The earliest `(deadline, slot)`: O(1).
    pub fn earliest(&self) -> (r: Option<(u64, u32)>)
        requires
            self.wf(),
        ensures
            r is None ==> forall|s: u32| !self.view().contains_key(s),
            r matches Some((d, s)) ==> self.view().contains_key(s) && self.view()[s] == d && forall|t: u32|
                self.view().contains_key(t) ==> kle((d, s), (#[trigger] self.view()[t], t)),
    {
        if self.n == 0 {
            proof {
                assert forall|s: u32| !self.view().contains_key(s) by {
                    if self.view().contains_key(s) {
                        assert(self.heap@[self.pos@[s as int] as int] == s);
                    }
                }
            }
            return None;
        }
        let s = self.heap[0];
        proof {
            assert forall|t: u32| self.view().contains_key(t) implies kle(self.key(0), (self.view()[t], t)) by {
                let i = self.pos@[t as int] as int;
                assert(self.heap@[i] == t);
                self.lemma_root_min(i);
            }
        }
        Some((self.dl[s as usize], s))
    }

    proof fn lemma_root_min(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.n,
        ensures
            kle(self.key(0), self.key(i)),
        decreases i,
    {
        if i > 0 {
            assert(kle(self.key((i - 1) / 2), self.key(i)));
            self.lemma_root_min((i - 1) / 2);
            lemma_kle_trans(self.key(0), self.key((i - 1) / 2), self.key(i));
        }
    }

    /// Exchanges heap positions `i` and `j`, keeping `pos` the inverse: O(1).
    fn swap(&mut self, i: usize, j: usize)
        requires
            old(self).sound(),
            i < old(self).n,
            j < old(self).n,
        ensures
            final(self).sound(),
            final(self).n == old(self).n,
            final(self).dl@ == old(self).dl@,
            final(self).heap@ == old(self).heap@.update(i as int, old(self).heap@[j as int]).update(
                j as int,
                old(self).heap@[i as int],
            ),
            final(self).view() == old(self).view(),
    {
        let a = self.heap[i];
        let b = self.heap[j];
        self.heap.set(i, b);
        self.heap.set(j, a);
        self.pos.set(b as usize, i as u32);
        self.pos.set(a as usize, j as u32);
        proof {
            assert(self.view() =~= old(self).view());
        }
    }

    /// Restores the order from `i0` upward: at most `lg(i0 + 1)` ticks.
    fn sift_up(&mut self, i0: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).sound(),
            i0 < old(self).n,
            old(self).ord_ex(i0 as int),
            old(self).up_extra(i0 as int),
            old(b).n() >= lg(i0 as nat + 1),
        ensures
            final(self).wf(),
            final(self).n == old(self).n,
            final(self).cap() == old(self).cap(),
            final(self).view() == old(self).view(),
            old(b).n() - final(b).n() <= lg(i0 as nat + 1),
            final(b).asked() <= old(b).asked(),
    {
        let ghost n0 = b.n();
        let mut i = i0;
        let mut done = false;
        while i > 0 && !done
            invariant
                b.asked() <= old(b).asked(),
                self.sound(),
                self.n == old(self).n,
                self.heap@.len() == old(self).heap@.len(),
                self.view() == old(self).view(),
                self.dl@ == old(self).dl@,
                i < self.n,
                self.ord_ex(i as int),
                self.up_extra(i as int),
                done ==> kle(self.key(((i - 1) / 2) as int), self.key(i as int)),
                n0 >= lg(i0 as nat + 1),
                n0 == old(b).n(),
                n0 - b.n() + lg(i as nat + 1) <= lg(i0 as nat + 1),
                b.n() <= n0,
            decreases i as int + (if done { 0int } else { 1int }),
        {
            let p = (i - 1) / 2;
            let hi = self.heap[i];
            let hp = self.heap[p];
            let di = self.dl[hi as usize];
            let dp = self.dl[hp as usize];
            if dp < di || (dp == di && hp <= hi) {
                done = true;
            } else {
                proof {
                    assert(lg(i as nat + 1) == 1 + lg(p as nat + 1));
                    assert(b.n() >= 1);
                }
                tick(Tracked(b), 1);
                let ghost h0 = *self;
                self.swap(i, p);
                proof {
                    assert forall|x: int| 0 <= x < self.n implies #[trigger] self.key(x) == (if x == i as int {
                        h0.key(p as int)
                    } else if x == p as int {
                        h0.key(i as int)
                    } else {
                        h0.key(x)
                    }) by {}
                    assert(kle(self.key(i as int), h0.key(p as int)));
                    assert forall|c: int| 1 <= c < self.n && c != p implies kle(
                        #[trigger] self.key((c - 1) / 2),
                        self.key(c),
                    ) by {
                        if c == i as int {
                        } else if (c - 1) / 2 == i as int {
                            assert(kle(h0.key(p as int), h0.key(c)));
                        } else if (c - 1) / 2 == p as int {
                            assert(kle(h0.key(p as int), h0.key(c)));
                            lemma_kle_trans(h0.key(i as int), h0.key(p as int), h0.key(c));
                        } else {
                            assert(c != p as int && c != i as int);
                        }
                    }
                    if p > 0 {
                        assert forall|c: int| 1 <= c < self.n && (c - 1) / 2 == p implies kle(
                            self.key(((p - 1) / 2) as int),
                            #[trigger] self.key(c),
                        ) by {
                            assert(kle(h0.key(((p - 1) / 2) as int), h0.key(p as int)));
                            if c == i as int {
                            } else {
                                assert(kle(h0.key(p as int), h0.key(c)));
                                lemma_kle_trans(h0.key(((p - 1) / 2) as int), h0.key(p as int), h0.key(c));
                            }
                        }
                    }
                }
                i = p;
            }
        }
        proof {
            if i == 0 {
                assert(self.ordered());
            } else {
                assert(self.ordered());
            }
        }
    }
    /// The smaller child of `i` (`i` has a child).
    fn min_child(&self, i: usize) -> (m: usize)
        requires
            self.sound(),
            2 * i + 1 < self.n,
        ensures
            m == 2 * i + 1 || m == 2 * i + 2,
            m < self.n,
            forall|c: int| 1 <= c < self.n && (c - 1) / 2 == i ==> kle(self.key(m as int), #[trigger] self.key(c)),
    {
        let l = 2 * i + 1;
        let r = l + 1;
        if r < self.n {
            let hl = self.heap[l];
            let hr = self.heap[r];
            let dl = self.dl[hl as usize];
            let dr = self.dl[hr as usize];
            if dr < dl || (dr == dl && hr <= hl) {
                return r;
            }
        }
        l
    }

    /// Restores the order from `i0` downward: at most `lg(n) - lg(i0 + 1)` ticks.
    fn sift_down(&mut self, i0: usize, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).sound(),
            i0 < old(self).n,
            old(self).ord_down(i0 as int),
            old(self).up_extra(i0 as int),
            old(b).n() + lg(i0 as nat + 1) >= lg(old(self).n as nat),
        ensures
            final(self).wf(),
            final(self).n == old(self).n,
            final(self).cap() == old(self).cap(),
            final(self).view() == old(self).view(),
            old(b).n() - final(b).n() + lg(i0 as nat + 1) <= lg(old(self).n as nat),
            final(b).asked() <= old(b).asked(),
    {
        let ghost n0 = b.n();
        proof {
            lemma_lg_mono(i0 as nat + 1, old(self).n as nat);
        }
        let mut i = i0;
        let mut done = false;
        while !done && 2 * i + 1 < self.n
            invariant
                b.asked() <= old(b).asked(),
                self.sound(),
                self.n == old(self).n,
                self.heap@.len() == old(self).heap@.len(),
                self.view() == old(self).view(),
                self.dl@ == old(self).dl@,
                i < self.n,
                self.ord_down(i as int),
                self.up_extra(i as int),
                done ==> forall|c: int|
                    1 <= c < self.n && (c - 1) / 2 == i ==> kle(self.key(i as int), #[trigger] self.key(c)),
                n0 == old(b).n(),
                b.n() + lg(i as nat + 1) >= lg(self.n as nat),
                b.n() <= n0,
                lg(i as nat + 1) <= lg(self.n as nat),
                lg(i0 as nat + 1) <= lg(i as nat + 1),
                n0 - b.n() == lg(i as nat + 1) - lg(i0 as nat + 1),
            decreases self.n - i, if done { 0int } else { 1int },
        {
            let m = self.min_child(i);
            let hi = self.heap[i];
            let hm = self.heap[m];
            let di = self.dl[hi as usize];
            let dm = self.dl[hm as usize];
            if di < dm || (di == dm && hi <= hm) {
                done = true;
            } else {
                proof {
                    lemma_lg_child(i as int, m as int);
                    lemma_lg_mono(m as nat + 1, self.n as nat);
                }
                tick(Tracked(b), 1);
                let ghost h0 = *self;
                self.swap(i, m);
                proof {
                    assert forall|x: int| 0 <= x < self.n implies #[trigger] self.key(x) == (if x == i as int {
                        h0.key(m as int)
                    } else if x == m as int {
                        h0.key(i as int)
                    } else {
                        h0.key(x)
                    }) by {}
                    assert(kle(h0.key(m as int), self.key(m as int)));
                    assert forall|c: int| 1 <= c < self.n && (c - 1) / 2 != m implies kle(
                        #[trigger] self.key((c - 1) / 2),
                        self.key(c),
                    ) by {
                        if c == m as int {
                        } else if (c - 1) / 2 == i as int {
                            assert(kle(h0.key(m as int), h0.key(c)));
                        } else {
                            if c == i as int {
                                assert(kle(h0.key(((i - 1) / 2) as int), h0.key(m as int)));
                            }
                        }
                    }
                    assert forall|c: int| 1 <= c < self.n && (c - 1) / 2 == m implies kle(
                        self.key(i as int),
                        #[trigger] self.key(c),
                    ) by {
                        assert(kle(h0.key(m as int), h0.key(c)));
                        assert(kle(self.key(i as int), h0.key(m as int)));
                    }
                }
                proof {
                    lemma_lg_mono(m as nat + 1, self.n as nat);
                }
                i = m;
            }
        }
        proof {
            assert(self.ordered());
        }
    }
    /// `s` has a timer.
    pub fn contains(&self, s: u32) -> (r: bool)
        requires
            self.wf(),
            s < self.cap(),
        ensures
            r == self.view().contains_key(s),
    {
        self.pos[s as usize] != NONE
    }

    /// Whether `s` has a timer at or before `now`: one look, O(1).
    pub fn due(&self, s: u32, now: u64) -> (r: bool)
        requires
            self.wf(),
            s < self.cap(),
        ensures
            r == (self.view().contains_key(s) && self.view()[s] <= now),
    {
        self.pos[s as usize] != NONE && self.dl[s as usize] <= now
    }

    /// Gives `s` the deadline `d` (a new timer, or a changed one): at most `tcost(count)` ticks.
    pub fn set(&mut self, s: u32, d: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            s < old(self).cap(),
            old(b).n() >= tcost(old(self).count()),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).view() == old(self).view().insert(s, d),
            old(b).n() - final(b).n() <= tcost(old(self).count()),
            final(b).asked() <= old(b).asked(),
    {
        let ghost h0 = *self;
        let p = self.pos[s as usize];
        if p == NONE {
            proof {
                let q = Seq::new(self.n as nat, |k: int| self.heap@[k]);
                assert forall|k: int| 0 <= k < q.len() implies (#[trigger] q[k]) < self.heap@.len() by {}
                assert(!q.contains(s)) by {
                    if q.contains(s) {
                        let k = choose|k: int| 0 <= k < q.len() && q[k] == s;
                        assert(self.pos@[s as int] == k);
                    }
                }
                unique_lt(q, self.heap@.len(), s);
            }
            let i = self.n;
            self.heap.set(i, s);
            self.pos.set(s as usize, i as u32);
            self.dl.set(s as usize, d);
            self.n = i + 1;
            proof {
                assert(self.sound());
                assert forall|x: int| 0 <= x < h0.n implies #[trigger] self.key(x) == h0.key(x) by {
                    assert(h0.heap@[x] != s);
                }
                assert(self.ord_ex(i as int));
                assert(self.up_extra(i as int));
                assert(self.view() =~= h0.view().insert(s, d));
                assert(lg(i as nat + 1) == lg(h0.count() + 1));
            }
            self.sift_up(i, Tracked(b));
        } else {
            let i = p as usize;
            let od = self.dl[s as usize];
            self.dl.set(s as usize, d);
            proof {
                assert(self.view() =~= h0.view().insert(s, d));
                lemma_lg_mono(i as nat + 1, h0.count() + 1);
                lemma_lg_mono(h0.count(), h0.count() + 1);
                assert(self.sound());
                assert forall|x: int| 0 <= x < self.n && x != i implies #[trigger] self.key(x) == h0.key(x) by {
                    assert(h0.heap@[x] != s) by {
                        assert(h0.pos@[s as int] == i);
                    }
                }
                assert(self.heap@[i as int] == s);
            }
            if d < od {
                proof {
                    // the key at `i` only fell: its children's order holds by transitivity (seed-stable, C11)
                    assert forall|c: int| 1 <= c < self.n && c != i implies kle(
                        #[trigger] self.key((c - 1) / 2),
                        self.key(c),
                    ) by {
                        assert(kle(h0.key((c - 1) / 2), h0.key(c)));
                        assert(self.key(c) == h0.key(c));
                        if (c - 1) / 2 == i {
                            assert(h0.key(i as int) == (od, s));
                            assert(self.key(i as int) == (d, s));
                        } else {
                            assert(self.key((c - 1) / 2) == h0.key((c - 1) / 2));
                        }
                    }
                    assert(self.ord_ex(i as int));
                    assert(self.up_extra(i as int));
                }
                self.sift_up(i, Tracked(b));
            } else if d > od {
                proof {
                    assert(self.ord_down(i as int));
                    assert(self.up_extra(i as int));
                }
                self.sift_down(i, Tracked(b));
            } else {
                proof {
                    assert(self.dl@ =~= h0.dl@);
                    assert(self.wf());
                }
            }
        }
    }

    /// Drops `s`'s timer, if any: at most `tcost(count)` ticks.
    pub fn remove(&mut self, s: u32, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            s < old(self).cap(),
            old(b).n() >= tcost(old(self).count()),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).view() == old(self).view().remove(s),
            old(b).n() - final(b).n() <= tcost(old(self).count()),
            final(b).asked() <= old(b).asked(),
    {
        let ghost h0 = *self;
        let p = self.pos[s as usize];
        if p == NONE {
            proof {
                assert(self.view() =~= h0.view().remove(s));
            }
            return ;
        }
        let i = p as usize;
        let last = self.n - 1;
        let moved = self.heap[last];
        self.pos.set(s as usize, NONE);
        self.n = last;
        if i == last {
            proof {
                assert(self.sound());
                assert forall|c: int| 1 <= c < self.n implies kle(#[trigger] self.key((c - 1) / 2), self.key(c)) by {
                    assert(kle(h0.key((c - 1) / 2), h0.key(c)));
                }
                assert(self.view() =~= h0.view().remove(s));
            }
            return ;
        }
        self.heap.set(i, moved);
        self.pos.set(moved as usize, i as u32);
        proof {
            assert(self.sound());
            assert(self.view() =~= h0.view().remove(s));
            lemma_lg_mono(i as nat + 1, h0.count() + 1);
            lemma_lg_mono(last as nat, h0.count() + 1);
            assert(self.dl@ == h0.dl@);
            assert forall|x: int| 0 <= x < self.n && x != i implies #[trigger] self.key(x) == h0.key(x) by {}
        }
        let dm = self.dl[moved as usize];
        let ds = self.dl[s as usize];
        if dm < ds || (dm == ds && moved <= s) {
            proof {
                assert forall|c: int| 1 <= c < self.n && c != i implies kle(
                    #[trigger] self.key((c - 1) / 2),
                    self.key(c),
                ) by {
                    if (c - 1) / 2 == i as int {
                        assert(kle(h0.key(i as int), h0.key(c)));
                    }
                }
                assert(self.up_extra(i as int)) by {
                    if i > 0 {
                        assert(kle(h0.key(((i - 1) / 2) as int), h0.key(i as int)));
                    }
                }
            }
            self.sift_up(i, Tracked(b));
        } else {
            proof {
                assert forall|c: int| 1 <= c < self.n && (c - 1) / 2 != i implies kle(
                    #[trigger] self.key((c - 1) / 2),
                    self.key(c),
                ) by {
                    if c == i as int {
                        assert(kle(h0.key(((i - 1) / 2) as int), h0.key(i as int)));
                    }
                }
                assert(self.up_extra(i as int)) by {
                    if i > 0 {
                        assert(kle(h0.key(((i - 1) / 2) as int), h0.key(i as int)));
                    }
                }
            }
            self.sift_down(i, Tracked(b));
        }
    }
}

} // verus!
