//! Pages by number, only those present: the log's pages (`vol`) and a transaction's (`pager`). A chained hash table. Page
//! numbers are handed out in order, so the number itself, modulo the rows, is a good hash.
use db_disk::page::PAGE;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Rows of the smallest table that is not empty.
pub const ROWS: usize = 16;

/// How a table holds the bytes of a page: alone, or with others, who can then have the table without a copy of its pages.
pub trait Held: View<V = Seq<u8>> + Sized {
    fn bytes(&self) -> (r: &Vec<u8>)
        ensures
            r@ == self@,
    ;

    fn hold(d: Vec<u8>) -> (r: Self)
        ensures
            r@ == d@,
    ;
}

impl Held for Vec<u8> {
    fn bytes(&self) -> (r: &Vec<u8>) {
        self
    }

    fn hold(d: Vec<u8>) -> (r: Self) {
        d
    }
}

impl Held for Arc<Vec<u8>> {
    fn bytes(&self) -> (r: &Vec<u8>) {
        &**self
    }

    fn hold(d: Vec<u8>) -> (r: Self) {
        Arc::new(d)
    }
}

pub struct Table<T = Vec<u8>> {
    /// Row `r` has the pages whose number is `r` modulo the number of rows.
    rows: Vec<Vec<(u64, T)>>,
    len: usize,
    map: Ghost<Map<u64, Seq<u8>>>,
}

/// Entry `i` of row `r`.
spec fn cell<T: Held>(rows: Seq<Vec<(u64, T)>>, r: int, i: int) -> (u64, T) {
    rows[r]@[i]
}

spec fn has<T: Held>(row: Seq<(u64, T)>, k: u64) -> bool {
    exists|i: int| 0 <= i < row.len() && (#[trigger] row[i]).0 == k
}

/// The rows hold `map` and nothing else, nothing twice.
spec fn holds<T: Held>(rows: Seq<Vec<(u64, T)>>, map: Map<u64, Seq<u8>>) -> bool {
    &&& forall|r: int, i: int| 0 <= r < rows.len() && 0 <= i < rows[r]@.len() ==> {
        let e = #[trigger] cell(rows, r, i);
        e.0 as int % rows.len() as int == r && map.contains_key(e.0) && map[e.0] == e.1@
    }
    &&& forall|r: int, i: int, j: int| 0 <= r < rows.len() && 0 <= i < j < rows[r]@.len()
        ==> (#[trigger] cell(rows, r, i)).0 != (#[trigger] cell(rows, r, j)).0
    &&& forall|k: u64| #[trigger] map.contains_key(k) ==> rows.len() > 0 && has(rows[k as int % rows.len() as int]@, k)
}

/// Page `b` of `m`, if it is present.
pub open spec fn at(m: Map<u64, Seq<u8>>, b: int) -> Option<Seq<u8>> {
    if 0 <= b <= u64::MAX && m.contains_key(b as u64) {
        Some(m[b as u64])
    } else {
        None
    }
}

/// `m` has whole pages, of the first `n`.
pub open spec fn paged(m: Map<u64, Seq<u8>>, n: nat) -> bool {
    forall|k: u64| #[trigger] m.contains_key(k) ==> k < n && m[k].len() == PAGE
}

impl<T: Held> Table<T> {
    pub closed spec fn inv(&self) -> bool {
        &&& holds(self.rows@, self.map@)
        &&& self.len == self.map@.len()
        &&& self.rows@.len() == 0 || self.rows@.len() >= ROWS
        &&& self.rows@.len() <= ROWS || self.rows@.len() <= 2 * self.len
    }

    /// The pages present.
    pub closed spec fn view(&self) -> Map<u64, Seq<u8>> {
        self.map@
    }

    /// Rows in memory.
    pub closed spec fn rows(&self) -> nat {
        self.rows@.len()
    }

    /// Memory is in proportion to the pages present.
    pub proof fn lemma_rows(&self)
        requires
            self.inv(),
        ensures
            self.rows() <= ROWS || self.rows() <= 2 * self@.len(),
    {
    }

    pub fn new() -> (t: Self)
        ensures
            t.inv(),
            t@ == Map::<u64, Seq<u8>>::empty(),
            t.rows() == 0,
    {
        Table { rows: Vec::new(), len: 0, map: Ghost(Map::empty()) }
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            n == self@.len(),
    {
        self.len
    }

    pub fn get(&self, k: u64) -> (r: Option<&T>)
        requires
            self.inv(),
        ensures
            r matches Some(d) ==> self@.contains_key(k) && self@[k] == d@,
            r is None ==> !self@.contains_key(k),
    {
        let n = self.rows.len();
        if n == 0 {
            return None;
        }
        let r = (k % n as u64) as usize;
        let row = &self.rows[r];
        let mut i: usize = 0;
        while i < row.len()
            invariant
                self.inv(),
                n == self.rows@.len() > 0,
                r == k as int % n as int,
                0 <= r < n,
                *row == self.rows@[r as int],
                i <= row@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] row@[j]).0 != k,
            decreases row@.len() - i,
        {
            if row[i].0 == k {
                assert(cell(self.rows@, r as int, i as int) == row@[i as int]);
                return Some(&row[i].1);
            }
            i += 1;
        }
        None
    }

    /// Puts page `k`, in place of the one there is.
    pub fn set(&mut self, k: u64, d: T)
        requires
            old(self).inv(),
            old(self)@.len() < usize::MAX,
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(k, d@),
            final(self)@.len() <= old(self)@.len() + 1,
    {
        if self.len >= self.rows.len() && self.len < usize::MAX / 2 {
            self.grow();
        }
        proof {
            if self.rows@.len() == 0 {
                assert(self.map@.dom() =~= Set::empty());
            }
        }
        self.place(k, d);
    }

    /// `set` into the rows there are.
    fn place(&mut self, k: u64, d: T)
        requires
            holds(old(self).rows@, old(self).map@),
            old(self).len == old(self).map@.len(),
            old(self).rows@.len() > 0,
            old(self).len < usize::MAX || old(self).map@.contains_key(k),
        ensures
            holds(final(self).rows@, final(self).map@),
            final(self).len == final(self).map@.len(),
            final(self).rows@.len() == old(self).rows@.len(),
            final(self).map@ == old(self).map@.insert(k, d@),
            old(self).len <= final(self).len <= old(self).len + 1,
    {
        let ghost (rows0, m0) = (self.rows@, self.map@);
        let ghost m1 = m0.insert(k, d@);
        let n = self.rows.len();
        let r = (k % n as u64) as usize;
        let mut row: Vec<(u64, T)> = Vec::new();
        self.rows.set_and_swap(r, &mut row);
        let ghost row0 = row@;
        let mut i: usize = 0;
        while i < row.len() && row[i].0 != k
            invariant
                i <= row@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] row@[j]).0 != k,
            decreases row@.len() - i,
        {
            i += 1;
        }
        assert forall|j: int| 0 <= j < row0.len() implies #[trigger] row0[j] == cell(rows0, r as int, j) by {}
        if i < row.len() {
            assert(cell(rows0, r as int, i as int).0 == k);
            assert(m1.dom() =~= m0.dom());
            row.set(i, (k, d));
        } else {
            assert(!m0.contains_key(k)) by {
                assert(m0.contains_key(k) ==> has(row0, k));
            }
            row.push((k, d));
            self.len = self.len + 1;
        }
        let ghost row1 = row@;
        self.rows.set(r, row);
        self.map = Ghost(m1);
        proof {
            let rows1 = self.rows@;
            assert forall|q: int, j: int| 0 <= q < rows1.len() && 0 <= j < rows1[q]@.len() implies {
                let e = #[trigger] cell(rows1, q, j);
                e.0 as int % n as int == q && m1.contains_key(e.0) && m1[e.0] == e.1@
            } by {
                if q != r || j != i {
                    let e = cell(rows0, q, j);
                    assert(cell(rows1, q, j) == e);
                    assert(e.0 != k);
                }
            }
            assert forall|q: int, a: int, b: int| 0 <= q < rows1.len() && 0 <= a < b < rows1[q]@.len() implies (#[trigger] cell(
                rows1,
                q,
                a,
            )).0 != (#[trigger] cell(rows1, q, b)).0 by {
                if q != r || a != i {
                    assert(cell(rows1, q, a) == cell(rows0, q, a));
                }
                if q != r || b != i {
                    assert(cell(rows1, q, b) == cell(rows0, q, b));
                }
            }
            assert forall|x: u64| #[trigger] m1.contains_key(x) implies has(rows1[x as int % n as int]@, x) by {
                let q = x as int % n as int;
                if x == k {
                    assert(row1[i as int].0 == k);
                } else {
                    assert(m0.contains_key(x));
                    let j = choose|j: int| 0 <= j < rows0[q]@.len() && (#[trigger] rows0[q]@[j]).0 == x;
                    assert(rows1[q]@[j].0 == x);
                }
            }
        }
    }

    /// Twice the rows.
    fn grow(&mut self)
        requires
            old(self).inv(),
            old(self).len < usize::MAX / 2,
            old(self).len >= old(self).rows@.len(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@,
            final(self).rows@.len() > final(self).len,
    {
        let ghost m = self.map@;
        let n0 = self.len;
        let n = if n0 < ROWS { ROWS } else { 2 * n0 };
        let ws = self.drain();
        let mut rows: Vec<Vec<(u64, T)>> = Vec::with_capacity(n);
        while rows.len() < n
            invariant
                rows@.len() <= n,
                forall|r: int| 0 <= r < rows@.len() ==> (#[trigger] rows@[r])@.len() == 0,
            decreases n - rows@.len(),
        {
            rows.push(Vec::new());
        }
        self.rows = rows;
        let mut ws = ws;
        let ghost w = ws@;
        while ws.len() > 0
            invariant
                ws@ == w.take(ws@.len() as int),
                ws@.len() <= w.len(),
                lists(w, m),
                holds(self.rows@, self.map@),
                self.len == self.map@.len(),
                self.rows@.len() == n > 0,
                forall|k: u64| #[trigger] self.map@.contains_key(k) ==> m.contains_key(k) && self.map@[k] == m[k],
                m.len() == n0 < usize::MAX,
                forall|j: int| ws@.len() <= j < w.len() ==> self.map@.contains_key((#[trigger] w[j]).0),
            decreases ws@.len(),
        {
            let ghost l = ws@.len() - 1;
            if let Some((k, d)) = ws.pop() {
                proof {
                    assert(w[l] == (k, d));
                    assert(m.contains_key(k) && m[k] == d@);
                    lemma_len_le(self.map@, m);
                }
                self.place(k, d);
                assert(ws@ =~= w.take(ws@.len() as int));
            }
        }
        proof {
            assert forall|k: u64| #[trigger] m.contains_key(k) implies self.map@.contains_key(k) by {
                let j = choose|j: int| 0 <= j < w.len() && (#[trigger] w[j]).0 == k;
                assert(self.map@.contains_key(w[j].0));
            }
            assert(self.map@ =~= m);
        }
    }

    /// Takes every page out, in no order.
    pub fn drain(&mut self) -> (ws: Vec<(u64, T)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == Map::<u64, Seq<u8>>::empty(),
            final(self).rows() == 0,
            lists(ws@, old(self)@),
            ws@.len() == old(self)@.len(),
    {
        let ghost m = self.map@;
        let mut t = Table::new();
        core::mem::swap(self, &mut t);
        let mut rows = t.rows;
        let ghost rows0 = rows@;
        let mut ws: Vec<(u64, T)> = Vec::with_capacity(t.len);
        while rows.len() > 0
            invariant
                holds(rows0, m),
                rows@.len() <= rows0.len(),
                rows@ == rows0.take(rows@.len() as int),
                forall|j: int| 0 <= j < ws@.len() ==> m.contains_key((#[trigger] ws@[j]).0) && m[ws@[j].0] == ws@[j].1@,
                forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 as int % rows0.len() as int >= rows@.len(),
                forall|i: int, j: int| 0 <= i < j < ws@.len() ==> (#[trigger] ws@[i]).0 != (#[trigger] ws@[j]).0,
                forall|k: u64| #[trigger] m.contains_key(k) && k as int % rows0.len() as int >= rows@.len() ==> has(ws@, k),
            decreases rows@.len(),
        {
            let ghost r = rows@.len() - 1;
            if let Some(row) = rows.pop() {
                let mut row = row;
                let ghost (row0, w0) = (row@, ws@);
                ws.append(&mut row);
                proof {
                    assert(rows@ =~= rows0.take(rows@.len() as int));
                    assert(row0 == rows0[r]@);
                    let w1 = ws@;
                    assert(w1 =~= w0 + row0);
                    assert forall|j: int| w0.len() <= j < w1.len() implies #[trigger] w1[j] == cell(rows0, r, j - w0.len()) by {}
                    assert forall|i: int, j: int| 0 <= i < j < w1.len() implies (#[trigger] w1[i]).0 != (#[trigger] w1[j]).0 by {
                        if j >= w0.len() && i >= w0.len() {
                            assert(cell(rows0, r, i - w0.len()).0 != cell(rows0, r, j - w0.len()).0);
                        }
                    }
                    assert forall|k: u64| #[trigger] m.contains_key(k) && k as int % rows0.len() as int >= r implies has(w1, k) by {
                        if k as int % rows0.len() as int == r {
                            let i = choose|i: int| 0 <= i < row0.len() && (#[trigger] row0[i]).0 == k;
                            assert(w1[w0.len() + i].0 == k);
                        } else {
                            let i = choose|i: int| 0 <= i < w0.len() && (#[trigger] w0[i]).0 == k;
                            assert(w1[i].0 == k);
                        }
                    }
                }
            }
        }
        proof {
            assert forall|k: u64| #[trigger] m.contains_key(k) implies has(ws@, k) by {
                assert(rows0.len() > 0);
                assert(k as int % rows0.len() as int >= 0);
            }
            lemma_lists_len(ws@, m);
        }
        ws
    }

    /// The numbers of the pages present, in no order.
    pub fn keys(&self) -> (ks: Vec<u64>)
        requires
            self.inv(),
        ensures
            forall|j: int| 0 <= j < ks@.len() ==> self@.contains_key(#[trigger] ks@[j]),
            forall|k: u64| #[trigger] self@.contains_key(k) ==> ks@.contains(k),
            ks@.len() == self@.len(),
    {
        let ghost (rows, m) = (self.rows@, self.map@);
        let mut ks: Vec<u64> = Vec::with_capacity(self.len);
        let mut r: usize = 0;
        while r < self.rows.len()
            invariant
                self.inv(),
                rows == self.rows@,
                m == self.map@,
                r <= rows.len(),
                forall|j: int| 0 <= j < ks@.len() ==> m.contains_key(#[trigger] ks@[j]),
                forall|k: u64| #[trigger] m.contains_key(k) && (k as int % rows.len() as int) < r ==> ks@.contains(k),
                forall|j: int| 0 <= j < ks@.len() ==> ((#[trigger] ks@[j]) as int % rows.len() as int) < r,
                ks@.no_duplicates(),
            decreases rows.len() - r,
        {
            let row = &self.rows[r];
            let ghost ks0 = ks@;
            let mut i: usize = 0;
            while i < row.len()
                invariant
                    self.inv(),
                    rows == self.rows@,
                    m == self.map@,
                    r < rows.len(),
                    *row == rows[r as int],
                    i <= row@.len(),
                    ks@.len() == ks0.len() + i,
                    forall|j: int| 0 <= j < ks0.len() ==> #[trigger] ks@[j] == ks0[j],
                    forall|j: int| 0 <= j < i ==> ks@[ks0.len() + j] == (#[trigger] row@[j]).0,
                    forall|j: int| 0 <= j < ks@.len() ==> m.contains_key(#[trigger] ks@[j]),
                    forall|j: int| 0 <= j < ks0.len() ==> ((#[trigger] ks0[j]) as int % rows.len() as int) < r,
                    forall|j: int| 0 <= j < ks@.len() ==> ((#[trigger] ks@[j]) as int % rows.len() as int) <= r,
                    ks@.no_duplicates(),
                decreases row@.len() - i,
            {
                assert(cell(rows, r as int, i as int) == row@[i as int]);
                proof {
                    assert forall|j: int| 0 <= j < ks@.len() implies ks@[j] != row@[i as int].0 by {
                        if j < ks0.len() {
                            assert(ks@[j] == ks0[j]);
                        } else {
                            assert(cell(rows, r as int, j - ks0.len()).0 != cell(rows, r as int, i as int).0);
                            assert(ks@[ks0.len() + (j - ks0.len())] == row@[j - ks0.len()].0);
                        }
                    }
                }
                ks.push(row[i].0);
                i += 1;
            }
            proof {
                assert forall|k: u64| #[trigger] m.contains_key(k) && (k as int % rows.len() as int) < r + 1 implies ks@.contains(k) by {
                    if k as int % rows.len() as int == r {
                        let j = choose|j: int| 0 <= j < row@.len() && (#[trigger] row@[j]).0 == k;
                        assert(ks@[ks0.len() + j] == k);
                    } else {
                        let j = choose|j: int| 0 <= j < ks0.len() && ks0[j] == k;
                        assert(ks@[j] == k);
                    }
                }
            }
            r += 1;
        }
        proof {
            assert forall|k: u64| #[trigger] m.contains_key(k) implies ks@.contains(k) by {
                assert(rows.len() > 0);
                assert(k as int % rows.len() as int >= 0);
            }
            ks@.unique_seq_to_set();
            assert(ks@.to_set() =~= m.dom());
        }
        ks
    }
}

/// Pages that are read elsewhere at the same time.
pub type Pages = Table<Arc<Vec<u8>>>;

impl Table<Arc<Vec<u8>>> {
    /// The same table again, with the same pages.
    pub fn share(&self) -> (t: Self)
        requires
            self.inv(),
        ensures
            t.inv(),
            t@ == self@,
    {
        let mut rows: Vec<Vec<(u64, Arc<Vec<u8>>)>> = Vec::with_capacity(self.rows.len());
        while rows.len() < self.rows.len()
            invariant
                rows@.len() <= self.rows@.len(),
                forall|r: int| 0 <= r < rows@.len() ==> (#[trigger] rows@[r])@.len() == self.rows@[r]@.len(),
                forall|r: int, i: int| 0 <= r < rows@.len() && 0 <= i < rows@[r]@.len() ==> {
                    let (a, b) = (#[trigger] cell(rows@, r, i), cell(self.rows@, r, i));
                    a.0 == b.0 && a.1@ == b.1@
                },
            decreases self.rows@.len() - rows@.len(),
        {
            let ghost rows0 = rows@;
            let from = &self.rows[rows.len()];
            let mut row: Vec<(u64, Arc<Vec<u8>>)> = Vec::with_capacity(from.len());
            while row.len() < from.len()
                invariant
                    row@.len() <= from@.len(),
                    forall|i: int| 0 <= i < row@.len() ==> (#[trigger] row@[i]).0 == from@[i].0 && row@[i].1@ == from@[i].1@,
                decreases from@.len() - row@.len(),
            {
                let e = &from[row.len()];
                row.push((e.0, e.1.clone()));
            }
            rows.push(row);
            proof {
                assert forall|r: int, i: int| 0 <= r < rows@.len() && 0 <= i < rows@[r]@.len() implies {
                    let (a, b) = (#[trigger] cell(rows@, r, i), cell(self.rows@, r, i));
                    a.0 == b.0 && a.1@ == b.1@
                } by {
                    if r < rows0.len() {
                        assert(rows@[r] == rows0[r]);
                        assert(cell(rows@, r, i) == cell(rows0, r, i));
                    }
                }
            }
        }
        let t = Table { rows, len: self.len, map: Ghost(self.map@) };
        proof {
            let (a, b, m) = (self.rows@, rows@, self.map@);
            assert forall|k: u64| #[trigger] m.contains_key(k) implies b.len() > 0 && has(b[k as int % b.len() as int]@, k) by {
                let r = k as int % a.len() as int;
                assert(has(a[r]@, k));
                let i = choose|i: int| 0 <= i < a[r]@.len() && (#[trigger] a[r]@[i]).0 == k;
                assert(cell(b, r, i).0 == cell(a, r, i).0);
                assert(b[r]@[i].0 == k);
            }
            assert forall|r: int, i: int, j: int| 0 <= r < b.len() && 0 <= i < j < b[r]@.len() implies (#[trigger] cell(b, r, i)).0 != (#[trigger] cell(
                b,
                r,
                j,
            )).0 by {
                assert(cell(a, r, i).0 != cell(a, r, j).0);
            }
        }
        t
    }
}

/// `ws` lists `m`, each page once.
pub open spec fn lists<T: Held>(ws: Seq<(u64, T)>, m: Map<u64, Seq<u8>>) -> bool {
    &&& forall|j: int| 0 <= j < ws.len() ==> m.contains_key((#[trigger] ws[j]).0) && m[ws[j].0] == ws[j].1@
    &&& forall|i: int, j: int| 0 <= i < j < ws.len() ==> (#[trigger] ws[i]).0 != (#[trigger] ws[j]).0
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==> exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == k
}

/// A page of `n` that is not among those present is one more.
pub proof fn lemma_fewer(m: Map<u64, Seq<u8>>, n: nat)
    requires
        forall|k: u64| #[trigger] m.contains_key(k) ==> k < n,
        n <= u64::MAX,
    ensures
        m.len() <= n,
{
    let s = Seq::new(n, |i: int| i as u64);
    assert forall|k: u64| m.contains_key(k) implies s.to_set().contains(k) by {
        assert(s[k as int] == k);
    }
    s.lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(m.dom(), s.to_set());
}

proof fn lemma_len_le(a: Map<u64, Seq<u8>>, b: Map<u64, Seq<u8>>)
    requires
        forall|k: u64| #[trigger] a.contains_key(k) ==> b.contains_key(k),
    ensures
        a.len() <= b.len(),
{
    assert forall|k: u64| a.dom().contains(k) implies b.dom().contains(k) by {
        assert(a.contains_key(k));
    }
    vstd::set_lib::lemma_len_subset(a.dom(), b.dom());
}

proof fn lemma_lists_len<T: Held>(ws: Seq<(u64, T)>, m: Map<u64, Seq<u8>>)
    requires
        lists(ws, m),
    ensures
        ws.len() == m.len(),
{
    let ks = ws.map_values(|e: (u64, T)| e.0);
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        if i < j {
            assert(ws[i].0 != ws[j].0);
        } else {
            assert(ws[j].0 != ws[i].0);
        }
    }
    assert(ks.no_duplicates());
    ks.unique_seq_to_set();
    assert(ks.to_set() =~= m.dom()) by {
        assert forall|k: u64| ks.to_set().contains(k) <==> m.contains_key(k) by {
            if m.contains_key(k) {
                let j = choose|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == k;
                assert(ks[j] == k);
            }
            if ks.contains(k) {
                let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
                assert(ws[j].0 == k);
            }
        }
    }
}

} // verus!
