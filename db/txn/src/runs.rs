//! A list with cheap insertion anywhere: a vector cut into runs of at most `RUN` elements. An insertion moves at most one
//! run and adds one to a number for each run after it, where a vector moves every element after the place.
use vstd::prelude::*;

verus! {

pub const RUN: usize = 512; // cut in half by `split`

pub struct Runs<T> {
    runs: Vec<Vec<T>>,
    /// Where each run starts in the whole.
    starts: Vec<usize>,
    /// As long as the whole. A vector of nothings takes no memory, and its length cannot pass `usize`.
    count: Vec<()>,
    all: Ghost<Seq<T>>,
}

/// Where the run after `r` starts, or the end of the `n` elements.
spec fn next(starts: Seq<usize>, n: int, r: int) -> int {
    if r + 1 < starts.len() { starts[r + 1] as int } else { n }
}

/// `runs`, put together, are `all`.
spec fn joined<T>(runs: Seq<Vec<T>>, starts: Seq<usize>, all: Seq<T>) -> bool {
    &&& runs.len() == starts.len()
    &&& runs.len() == 0 ==> all.len() == 0
    &&& runs.len() > 0 ==> starts[0] == 0
    &&& forall|r: int, s: int| 0 <= r < s < runs.len() ==> #[trigger] starts[r] + runs[r]@.len() <= #[trigger] starts[s]
    &&& forall|r: int| 0 <= r < runs.len() ==> #[trigger] next(starts, all.len() as int, r) == starts[r] + runs[r]@.len()
    &&& forall|r: int| 0 <= r < runs.len() ==> #[trigger] starts[r] + runs[r]@.len() <= all.len()
    &&& forall|r: int, i: int| 0 <= r < runs.len() && 0 <= i < runs[r]@.len() ==> #[trigger] runs[r]@[i] == all[starts[r] + i]
}

spec fn fit<T>(runs: Seq<Vec<T>>, starts: Seq<usize>, all: Seq<T>) -> bool {
    &&& joined(runs, starts, all)
    &&& forall|r: int| 0 <= r < runs.len() ==> (#[trigger] runs[r])@.len() > 0
}

/// `b` is `a` with run `r` cut in two at `at`.
spec fn cut<T>(a: Seq<Vec<T>>, sa: Seq<usize>, b: Seq<Vec<T>>, sb: Seq<usize>, all: Seq<T>, r: int, at: int) -> bool {
    &&& joined(a, sa, all)
    &&& 0 <= r < a.len()
    &&& 0 <= at <= a[r]@.len()
    &&& b.len() == a.len() + 1 == sb.len()
    &&& forall|s: int| 0 <= s < r ==> #[trigger] b[s] == a[s]
    &&& forall|s: int| 0 <= s <= r ==> #[trigger] sb[s] == sa[s]
    &&& b[r]@ == a[r]@.take(at)
    &&& b[r + 1]@ == a[r]@.skip(at)
    &&& sb[r + 1] == sa[r] + at
    &&& forall|s: int| r + 1 < s < b.len() ==> #[trigger] b[s] == a[s - 1]
    &&& forall|s: int| r + 1 < s < b.len() ==> #[trigger] sb[s] == sa[s - 1]
}

proof fn lemma_cut<T>(a: Seq<Vec<T>>, sa: Seq<usize>, b: Seq<Vec<T>>, sb: Seq<usize>, all: Seq<T>, r: int, at: int)
    requires
        cut(a, sa, b, sb, all, r, at),
    ensures
        joined(b, sb, all),
{
    lemma_cut_holds(a, sa, b, sb, all, r, at);
    lemma_cut_order(a, sa, b, sb, all, r, at);
    let n = all.len() as int;
    let old = |s: int| if s <= r { s } else { s - 1 };
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] sb[s] + b[s]@.len() <= n by {
        assert(sa[old(s)] + a[old(s)]@.len() <= n);
    }
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] next(sb, n, s) == sb[s] + b[s]@.len() by {
        assert(next(sa, n, old(s)) == sa[old(s)] + a[old(s)]@.len());
    }
}

proof fn lemma_cut_order<T>(a: Seq<Vec<T>>, sa: Seq<usize>, b: Seq<Vec<T>>, sb: Seq<usize>, all: Seq<T>, r: int, at: int)
    requires
        cut(a, sa, b, sb, all, r, at),
    ensures
        forall|s: int, t: int| 0 <= s < t < b.len() ==> #[trigger] sb[s] + b[s]@.len() <= #[trigger] sb[t],
{
    let old = |s: int| if s <= r { s } else { s - 1 };
    assert forall|s: int, t: int| 0 <= s < t < b.len() implies #[trigger] sb[s] + b[s]@.len() <= #[trigger] sb[t] by {
        if old(s) < old(t) {
            assert(sa[old(s)] + a[old(s)]@.len() <= sa[old(t)]);
        }
    }
}

proof fn lemma_cut_holds<T>(a: Seq<Vec<T>>, sa: Seq<usize>, b: Seq<Vec<T>>, sb: Seq<usize>, all: Seq<T>, r: int, at: int)
    requires
        cut(a, sa, b, sb, all, r, at),
    ensures
        forall|s: int, j: int| 0 <= s < b.len() && 0 <= j < b[s]@.len() ==> #[trigger] b[s]@[j] == all[sb[s] + j],
{
    let old = |s: int| if s <= r { s } else { s - 1 };
    assert forall|s: int, j: int| 0 <= s < b.len() && 0 <= j < b[s]@.len() implies #[trigger] b[s]@[j] == all[sb[s] + j] by {
        let i = if s == r + 1 { j + at } else { j };
        assert(a[old(s)]@[i] == all[sa[old(s)] + i]);
    }
}

/// Run `r` changed to one that is `d` longer, in the whole too, and those after it moved by as much.
proof fn lemma_changed<T>(a: Seq<Vec<T>>, sa: Seq<usize>, xs: Seq<T>, b: Seq<Vec<T>>, sb: Seq<usize>, ys: Seq<T>, r: int, d: int)
    requires
        joined(a, sa, xs),
        0 <= r < a.len() == b.len() == sb.len(),
        ys.len() == xs.len() + d,
        b[r]@.len() == a[r]@.len() + d,
        forall|s: int| 0 <= s < a.len() && s != r ==> #[trigger] b[s] == a[s],
        forall|s: int| 0 <= s <= r ==> #[trigger] sb[s] == sa[s],
        forall|s: int| r < s < a.len() ==> #[trigger] sb[s] == sa[s] + d,
        forall|j: int| 0 <= j < sa[r] ==> #[trigger] ys[j] == xs[j],
        forall|j: int| sa[r] + b[r]@.len() <= j < ys.len() ==> #[trigger] ys[j] == xs[j - d],
        forall|j: int| 0 <= j < b[r]@.len() ==> #[trigger] b[r]@[j] == ys[sa[r] + j],
    ensures
        joined(b, sb, ys),
{
    let n = ys.len() as int;
    assert(sa[r] + a[r]@.len() <= xs.len());
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] sb[s] + b[s]@.len() <= n by {
        assert(sa[s] + a[s]@.len() <= xs.len());
        if s < r {
            assert(sa[s] + a[s]@.len() <= sa[r]);
        }
    }
    assert forall|s: int, t: int| 0 <= s < t < b.len() implies #[trigger] sb[s] + b[s]@.len() <= #[trigger] sb[t] by {
        assert(sa[s] + a[s]@.len() <= sa[t]);
        if s < r < t {
            assert(sa[s] + a[s]@.len() <= sa[r]);
            assert(sa[r] + a[r]@.len() <= sa[t]);
        }
    }
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] next(sb, n, s) == sb[s] + b[s]@.len() by {
        assert(next(sa, xs.len() as int, s) == sa[s] + a[s]@.len());
    }
    assert forall|s: int, j: int| 0 <= s < b.len() && 0 <= j < b[s]@.len() implies #[trigger] b[s]@[j] == ys[sb[s] + j] by {
        if s < r {
            assert(sa[s] + a[s]@.len() <= sa[r]);
            assert(a[s]@[j] == xs[sa[s] + j]);
        } else if s > r {
            assert(sa[r] + a[r]@.len() <= sa[s]);
            assert(sa[s] + a[s]@.len() <= xs.len());
            assert(a[s]@[j] == xs[sa[s] + j]);
        }
    }
}

/// One element more, in a run of its own.
proof fn lemma_pushed<T>(a: Seq<Vec<T>>, sa: Seq<usize>, xs: Seq<T>, b: Seq<Vec<T>>, sb: Seq<usize>, ys: Seq<T>, x: T)
    requires
        joined(a, sa, xs),
        b.len() == a.len() + 1 == sb.len(),
        forall|s: int| 0 <= s < a.len() ==> #[trigger] b[s] == a[s],
        forall|s: int| 0 <= s < a.len() ==> #[trigger] sb[s] == sa[s],
        b.last()@ == seq![x],
        sb.last() == xs.len(),
        ys == xs.push(x),
    ensures
        joined(b, sb, ys),
{
    let (n, k) = (xs.len() as int, a.len() as int);
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] sb[s] + b[s]@.len() <= n + 1 by {
        assert(s < k ==> sa[s] + a[s]@.len() <= n);
    }
    assert forall|s: int, t: int| 0 <= s < t < b.len() implies #[trigger] sb[s] + b[s]@.len() <= #[trigger] sb[t] by {
        assert(sa[s] + a[s]@.len() <= n);
        assert(t < k ==> sa[s] + a[s]@.len() <= sa[t]);
    }
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] next(sb, n + 1, s) == sb[s] + b[s]@.len() by {
        assert(s < k ==> next(sa, n, s) == sa[s] + a[s]@.len());
    }
    assert forall|s: int, j: int| 0 <= s < b.len() && 0 <= j < b[s]@.len() implies #[trigger] b[s]@[j] == ys[sb[s] + j] by {
        if s < k {
            assert(sa[s] + a[s]@.len() <= n);
            assert(a[s]@[j] == xs[sa[s] + j]);
        }
    }
}

/// Leaving out a run with nothing in it.
proof fn lemma_without<T>(a: Seq<Vec<T>>, sa: Seq<usize>, b: Seq<Vec<T>>, sb: Seq<usize>, all: Seq<T>, r: int)
    requires
        joined(a, sa, all),
        0 <= r < a.len(),
        a[r]@.len() == 0,
        b.len() == a.len() - 1 == sb.len(),
        forall|s: int| 0 <= s < r ==> #[trigger] b[s] == a[s],
        forall|s: int| 0 <= s < r ==> #[trigger] sb[s] == sa[s],
        forall|s: int| r <= s < b.len() ==> #[trigger] b[s] == a[s + 1],
        forall|s: int| r <= s < b.len() ==> #[trigger] sb[s] == sa[s + 1],
    ensures
        joined(b, sb, all),
{
    let n = all.len() as int;
    let old = |s: int| if s < r { s } else { s + 1 };
    assert(next(sa, n, r) == sa[r]);
    if r > 0 {
        assert(next(sa, n, r - 1) == sa[r - 1] + a[r - 1]@.len());
    }
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] sb[s] + b[s]@.len() <= n by {
        assert(sa[old(s)] + a[old(s)]@.len() <= n);
    }
    assert forall|s: int, t: int| 0 <= s < t < b.len() implies #[trigger] sb[s] + b[s]@.len() <= #[trigger] sb[t] by {
        assert(sa[old(s)] + a[old(s)]@.len() <= sa[old(t)]);
    }
    assert forall|s: int| 0 <= s < b.len() implies #[trigger] next(sb, n, s) == sb[s] + b[s]@.len() by {
        assert(next(sa, n, old(s)) == sa[old(s)] + a[old(s)]@.len());
    }
    assert forall|s: int, j: int| 0 <= s < b.len() && 0 <= j < b[s]@.len() implies #[trigger] b[s]@[j] == all[sb[s] + j] by {
        assert(a[old(s)]@[j] == all[sa[old(s)] + j]);
    }
}

impl<T> View for Runs<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.all@
    }
}

impl<T> Runs<T> {
    pub closed spec fn wf(&self) -> bool {
        &&& fit(self.runs@, self.starts@, self.all@)
        &&& self.count@.len() == self.all@.len()
        &&& forall|r: int| 0 <= r < self.runs@.len() ==> (#[trigger] self.runs@[r])@.len() <= RUN
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
    {
        Runs { runs: Vec::new(), starts: Vec::new(), count: Vec::new(), all: Ghost(Seq::empty()) }
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self@.len(),
    {
        self.count.len()
    }

    /// The run that has element `i`.
    fn run_of(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r < self.runs@.len(),
            self.starts@[r as int] <= i < self.starts@[r as int] + self.runs@[r as int]@.len(),
    {
        let mut lo = 0usize;
        let mut hi = self.runs.len();
        while hi - lo > 1
            invariant
                self.wf(),
                i < self@.len(),
                lo < hi <= self.runs@.len(),
                self.starts@[lo as int] <= i,
                hi < self.runs@.len() ==> i < self.starts@[hi as int],
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if self.starts[mid] <= i {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        proof {
            assert(next(self.starts@, self.all@.len() as int, lo as int) == self.starts@[lo as int] + self.runs@[lo as int]@.len());
        }
        lo
    }

    pub fn at(&self, i: usize) -> (x: &T)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            *x == self@[i as int],
    {
        let r = self.run_of(i);
        let run = &self.runs[r];
        &run[i - self.starts[r]]
    }

    pub fn set(&mut self, i: usize, x: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
    {
        let r = self.run_of(i);
        let at = i - self.starts[r];
        let mut run = Vec::new();
        self.runs.set_and_swap(r, &mut run);
        run.set(at, x);
        self.runs.set_and_swap(r, &mut run);
        self.all = Ghost(self.all@.update(i as int, x));
        proof {
            let (a, b) = (old(self), &*self);
            assert(forall|s: int| 0 <= s < a.runs@.len() && s != r ==> #[trigger] b.runs@[s] == a.runs@[s]);
            assert(b.runs@[r as int]@ == a.runs@[r as int]@.update(at as int, x));
            assert forall|j: int| 0 <= j < b.runs@[r as int]@.len() implies #[trigger] b.runs@[r as int]@[j] == b.all@[a.starts@[r as int] + j] by {
                assert(a.runs@[r as int]@[j] == a.all@[a.starts@[r as int] + j]);
            }
            lemma_changed(a.runs@, a.starts@, a.all@, b.runs@, b.starts@, b.all@, r as int, 0);
        }
    }

    /// Moves where the runs from `r` on start by one.
    fn shift(&mut self, r: usize, more: bool)
        requires
            r <= old(self).starts@.len(),
            forall|s: int| r <= s < old(self).starts@.len() ==> if more { #[trigger] old(self).starts@[s] < usize::MAX } else {
                old(self).starts@[s] > 0 },
        ensures
            final(self).runs == old(self).runs,
            final(self).count == old(self).count,
            final(self).all == old(self).all,
            final(self).starts@.len() == old(self).starts@.len(),
            forall|s: int| 0 <= s < r ==> #[trigger] final(self).starts@[s] == old(self).starts@[s],
            forall|s: int| r <= s < old(self).starts@.len() ==> #[trigger] final(self).starts@[s] == old(self).starts@[s] + if more { 1int } else {
                -1 },
    {
        let mut s = r;
        while s < self.starts.len()
            invariant
                r <= s <= self.starts@.len() == old(self).starts@.len(),
                self.runs == old(self).runs,
                self.count == old(self).count,
                self.all == old(self).all,
                forall|s: int| r <= s < old(self).starts@.len() ==> if more { #[trigger] old(self).starts@[s] < usize::MAX } else {
                    old(self).starts@[s] > 0 },
                forall|t: int| 0 <= t < r || s <= t < self.starts@.len() ==> #[trigger] self.starts@[t] == old(self).starts@[t],
                forall|t: int| r <= t < s ==> #[trigger] self.starts@[t] == old(self).starts@[t] + if more { 1int } else { -1 },
            decreases self.starts@.len() - s,
        {
            let at = self.starts[s];
            assert(at == old(self).starts@[s as int]);
            self.starts.set(s, if more { at + 1 } else { at - 1 });
            s += 1;
        }
    }

    /// Cuts run `r` in two if it has grown too long.
    fn split(&mut self, r: usize)
        requires
            fit(old(self).runs@, old(self).starts@, old(self).all@),
            old(self).count@.len() == old(self).all@.len(),
            r < old(self).runs@.len(),
            old(self).runs@[r as int]@.len() <= RUN + 1,
            forall|s: int| 0 <= s < old(self).runs@.len() && s != r ==> (#[trigger] old(self).runs@[s])@.len() <= RUN,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@,
    {
        if self.runs[r].len() <= RUN {
            return;
        }
        let mut run = Vec::new();
        self.runs.set_and_swap(r, &mut run);
        let tail = run.split_off(256);
        let at = self.starts[r];
        let _n = self.count.len();
        proof {
            assert(at + old(self).runs@[r as int]@.len() <= self.all@.len());
        }
        self.runs.set_and_swap(r, &mut run);
        self.runs.insert(r + 1, tail);
        self.starts.insert(r + 1, at + 256);
        proof {
            let (a, b) = (old(self), &*self);
            let r = r as int;
            assert(forall|s: int| 0 <= s < r ==> #[trigger] b.runs@[s] == a.runs@[s] && b.starts@[s] == a.starts@[s]);
            assert(forall|s: int| r + 1 < s < b.runs@.len() ==> #[trigger] b.runs@[s] == a.runs@[s - 1] && b.starts@[s] == a.starts@[s - 1]);
            assert(b.runs@[r]@ == a.runs@[r]@.take(256));
            assert(b.runs@[r + 1]@ == a.runs@[r]@.skip(256));
            lemma_cut(a.runs@, a.starts@, b.runs@, b.starts@, a.all@, r, 256);
        }
    }

    pub fn insert(&mut self, i: usize, x: T)
        requires
            old(self).wf(),
            i <= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(i as int, x),
    {
        let n = self.count.len();
        let k = self.runs.len();
        // in order is the common case, and leaves the runs full
        if i == n && (k == 0 || self.runs[k - 1].len() == RUN) {
            let mut run = Vec::new();
            run.push(x);
            self.count.push(());
            self.runs.push(run);
            self.starts.push(n);
            self.all = Ghost(self.all@.insert(i as int, x));
            proof {
                let (a, b) = (old(self), &*self);
                assert(forall|s: int| 0 <= s < k ==> #[trigger] b.runs@[s] == a.runs@[s] && b.starts@[s] == a.starts@[s]);
                assert(b.all@ =~= a.all@.push(x));
                lemma_pushed(a.runs@, a.starts@, a.all@, b.runs@, b.starts@, b.all@, x);
            }
            return;
        }
        proof {
            if i == n {
                assert(next(self.starts@, n as int, k - 1) == self.starts@[k - 1] + self.runs@[k - 1]@.len());
            }
        }
        let r = if i == n { k - 1 } else { self.run_of(i) };
        self.count.push(());
        let at = i - self.starts[r];
        let mut run = Vec::new();
        self.runs.set_and_swap(r, &mut run);
        run.insert(at, x);
        self.runs.set_and_swap(r, &mut run);
        self.all = Ghost(self.all@.insert(i as int, x));
        proof {
            assert forall|s: int| r + 1 <= s < self.starts@.len() implies #[trigger] self.starts@[s] < usize::MAX by {
                assert(old(self).runs@[s]@.len() > 0);
            }
        }
        self.shift(r + 1, true);
        proof {
            let (a, b) = (old(self), &*self);
            let r = r as int;
            assert(forall|s: int| 0 <= s < k && s != r ==> #[trigger] b.runs@[s] == a.runs@[s]);
            assert(b.runs@[r]@ == a.runs@[r]@.insert(at as int, x));
            assert forall|j: int| 0 <= j < b.runs@[r]@.len() implies #[trigger] b.runs@[r]@[j] == b.all@[a.starts@[r] + j] by {
                if j < at {
                    assert(a.runs@[r]@[j] == a.all@[a.starts@[r] + j]);
                } else if j > at {
                    assert(a.runs@[r]@[j - 1] == a.all@[a.starts@[r] + j - 1]);
                }
            }
            lemma_changed(a.runs@, a.starts@, a.all@, b.runs@, b.starts@, b.all@, r, 1);
        }
        self.split(r);
    }

    /// Leaves out run `r` if nothing is in it.
    fn close(&mut self, r: usize)
        requires
            joined(old(self).runs@, old(self).starts@, old(self).all@),
            old(self).count@.len() == old(self).all@.len(),
            r < old(self).runs@.len(),
            forall|s: int| 0 <= s < old(self).runs@.len() ==> (#[trigger] old(self).runs@[s])@.len() <= RUN,
            forall|s: int| 0 <= s < old(self).runs@.len() && s != r ==> (#[trigger] old(self).runs@[s])@.len() > 0,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@,
    {
        if self.runs[r].len() == 0 {
            let _run = self.runs.remove(r);
            let _at = self.starts.remove(r);
            proof {
                lemma_without(old(self).runs@, old(self).starts@, self.runs@, self.starts@, self.all@, r as int);
            }
        }
    }

    pub fn remove(&mut self, i: usize) -> (x: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            x == old(self)@[i as int],
            final(self).wf(),
            final(self)@ == old(self)@.remove(i as int),
    {
        let r = self.run_of(i);
        let at = i - self.starts[r];
        let mut run = Vec::new();
        self.runs.set_and_swap(r, &mut run);
        let x = run.remove(at);
        self.runs.set_and_swap(r, &mut run);
        let _one = self.count.pop();
        let _k = self.runs.len();
        self.all = Ghost(self.all@.remove(i as int));
        proof {
            assert forall|s: int| r + 1 <= s < self.starts@.len() implies #[trigger] self.starts@[s] > 0 by {
                assert(old(self).starts@[r as int] + old(self).runs@[r as int]@.len() <= old(self).starts@[s]);
            }
        }
        self.shift(r + 1, false);
        proof {
            let (a, b) = (old(self), &*self);
            let r = r as int;
            assert(forall|s: int| 0 <= s < a.runs@.len() && s != r ==> #[trigger] b.runs@[s] == a.runs@[s]);
            assert(b.runs@[r]@ == a.runs@[r]@.remove(at as int));
            assert forall|j: int| 0 <= j < b.runs@[r]@.len() implies #[trigger] b.runs@[r]@[j] == b.all@[a.starts@[r] + j] by {
                if j < at {
                    assert(a.runs@[r]@[j] == a.all@[a.starts@[r] + j]);
                } else {
                    assert(a.runs@[r]@[j + 1] == a.all@[a.starts@[r] + j + 1]);
                }
            }
            lemma_changed(a.runs@, a.starts@, a.all@, b.runs@, b.starts@, b.all@, r, -1);
            assert(a.runs@[r]@[at as int] == a.all@[a.starts@[r] + at]);
        }
        self.close(r);
        x
    }

    /// The whole in one vector.
    pub fn into_vec(self) -> (v: Vec<T>)
        requires
            self.wf(),
        ensures
            v@ == self@,
    {
        let ghost all = self@;
        let ghost runs = self.runs@;
        let ghost starts = self.starts@;
        let mut v: Vec<T> = Vec::with_capacity(self.count.len());
        let mut rest = self.runs;
        let k = rest.len();
        let mut r = 0;
        while r < k
            invariant
                r <= k == rest@.len() == runs.len(),
                fit(runs, starts, all),
                forall|s: int| r <= s < k ==> #[trigger] rest@[s] == runs[s],
                v@ == all.take(if r < k { starts[r as int] as int } else { all.len() as int }),
            decreases k - r,
        {
            let mut run = Vec::new();
            rest.set_and_swap(r, &mut run);
            let ghost v0 = v@;
            v.append(&mut run);
            proof {
                let s = r as int;
                assert(next(starts, all.len() as int, s) == starts[s] + runs[s]@.len());
                assert(v@ =~= all.take(starts[s] + runs[s]@.len())) by {
                    assert forall|j: int| 0 <= j < v@.len() implies v@[j] == all[j] by {
                        if j >= starts[s] {
                            assert(runs[s]@[j - starts[s]] == all[starts[s] + (j - starts[s])]);
                        }
                    }
                }
            }
            r += 1;
        }
        proof {
            assert(all.take(all.len() as int) =~= all);
        }
        v
    }
}

} // verus!
