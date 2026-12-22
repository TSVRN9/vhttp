//! Pages read from the file lately, so that `Vol::read` need not go to the device and check the sum each time. The cache is in `SHARDS` parts,
//! each behind its own lock, so that readers of different pages rarely meet; page `k` can only be in part `k % SHARDS`, there in one row, and the one
//! of its row not used for the longest makes room for another. Reading fills it, through a shared reference: hence the locks (`vstd`'s, proved).
//! What a lock promises of its part, `Clean`, is what a read of the device would have answered. What is handed out is the page itself, shared (`Arc`), so nothing is copied.
use crate::redo::*;
use db_disk::page::PAGE;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::rwlock::*;

verus! {

pub const SHARDS: usize = 16;

pub const WAYS: usize = 8;

/// Pages kept at most when nobody says otherwise: 8 MiB.
pub const PAGES: usize = 2048;

type Row = Vec<(u64, Arc<Vec<u8>>)>;

/// What a page that was read may be: right, or anything if there was none and the device fails.
pub struct Clean {
    pub pages: Pgs,
    pub faulty: bool,
}

impl Clean {
    pub open spec fn ok(&self, k: u64, d: Seq<u8>) -> bool {
        &&& k < self.pages.len()
        &&& d.len() == PAGE
        &&& self.pages[k as int] matches Some(x) ==> d == x
    }
}

/// One part. In a row the last is the one used last.
struct Shard {
    rows: Vec<Row>,
}

/// The row of page `k` among `n`.
spec fn row_of(k: u64, n: int) -> int {
    (k as int / SHARDS as int) % n
}

/// Which part it is, and what is promised of the pages in it.
struct Part {
    s: int,
    c: Clean,
}

impl Part {
    spec fn row_ok(&self, n: int, r: int, row: Seq<(u64, Arc<Vec<u8>>)>) -> bool {
        forall|i: int| 0 <= i < row.len() ==> {
            &&& (#[trigger] row[i]).0 as int % SHARDS as int == self.s
            &&& row_of(row[i].0, n) == r
            &&& self.c.ok(row[i].0, row[i].1@)
        }
    }

    spec fn all_ok(&self, rows: Seq<Row>) -> bool {
        &&& rows.len() > 0
        &&& forall|r: int| 0 <= r < rows.len() ==> self.row_ok(rows.len() as int, r, (#[trigger] rows[r])@)
    }
}

impl RwLockPredicate<Shard> for Part {
    closed spec fn inv(self, v: Shard) -> bool {
        self.all_ok(v.rows@)
    }
}

/// Where page `k` is in a part of `n` rows.
fn place(k: u64, n: usize) -> (r: usize)
    requires
        n > 0,
    ensures
        r < n,
        r == row_of(k, n as int),
{
    (k / SHARDS as u64 % n as u64) as usize
}

impl Shard {
    fn new(n: usize, Ghost(c): Ghost<Part>) -> (r: Self)
        requires
            n > 0,
        ensures
            c.inv(r),
    {
        let mut rows: Vec<Row> = Vec::new();
        while rows.len() < n
            invariant
                n > 0,
                rows@.len() <= n,
                forall|r: int| 0 <= r < rows@.len() ==> (#[trigger] rows@[r])@.len() == 0,
            decreases n - rows@.len(),
        {
            rows.push(Vec::new());
        }
        Shard { rows }
    }

    /// Page `k` if it is kept; it is then the one used last.
    fn find(&mut self, k: u64, Ghost(c): Ghost<Part>) -> (r: Option<Arc<Vec<u8>>>)
        requires
            c.inv(*old(self)),
        ensures
            c.inv(*final(self)),
            r matches Some(d) ==> c.c.ok(k, d@),
    {
        let r = place(k, self.rows.len());
        let mut row: Row = Vec::new();
        self.rows.set_and_swap(r, &mut row);
        let mut found = None;
        let mut i: usize = 0;
        while i < row.len() && row[i].0 != k
            invariant
                i <= row@.len(),
            decreases row@.len() - i,
        {
            i += 1;
        }
        if i < row.len() {
            let e = row.remove(i);
            found = Some(e.1.clone());
            row.push(e);
        }
        self.rows.set(r, row);
        found
    }

    /// Keeps page `k`. If another thread has kept it since, twice: the older goes first.
    fn add(&mut self, k: u64, d: Arc<Vec<u8>>, Ghost(c): Ghost<Part>)
        requires
            c.inv(*old(self)),
            c.c.ok(k, d@),
            k as int % SHARDS as int == c.s,
        ensures
            c.inv(*final(self)),
    {
        let r = place(k, self.rows.len());
        let mut row: Row = Vec::new();
        self.rows.set_and_swap(r, &mut row);
        if row.len() >= WAYS {
            row.remove(0);
        }
        row.push((k, d));
        self.rows.set(r, row);
    }

    /// None of its pages is one of `gone`.
    spec fn without(&self, gone: spec_fn(u64) -> bool) -> bool {
        forall|r: int, i: int| 0 <= r < self.rows@.len() && 0 <= i < self.rows@[r]@.len() ==> !gone((#[trigger] self.rows@[r]@[i]).0)
    }

    /// Forgets page `k`.
    fn drop1(&mut self, k: u64, Ghost(c): Ghost<Part>, Ghost(g0): Ghost<spec_fn(u64) -> bool>, Ghost(g1): Ghost<spec_fn(u64) -> bool>)
        requires
            c.inv(*old(self)),
            old(self).without(g0),
            forall|x: u64| #[trigger] g1(x) ==> g0(x) || x == k,
        ensures
            c.inv(*final(self)),
            final(self).without(g1),
    {
        let ghost s0 = self.rows@;
        let r = place(k, self.rows.len());
        let mut row: Row = Vec::new();
        self.rows.set_and_swap(r, &mut row);
        assert(row@ == s0[r as int]@);
        assert forall|j: int| 0 <= j < row@.len() implies !g0((#[trigger] row@[j]).0) by {
            assert(row@[j] == s0[r as int]@[j]);
        }
        let mut i: usize = 0;
        while i < row.len()
            invariant
                i <= row@.len(),
                c.row_ok(s0.len() as int, r as int, row@),
                forall|j: int| 0 <= j < row@.len() ==> !g0((#[trigger] row@[j]).0),
                forall|j: int| 0 <= j < i ==> (#[trigger] row@[j]).0 != k,
            decreases row@.len() - i,
        {
            if row[i].0 == k {
                row.remove(i);
            } else {
                i += 1;
            }
        }
        self.rows.set(r, row);
        proof {
            assert forall|q: int, j: int| 0 <= q < self.rows@.len() && 0 <= j < self.rows@[q]@.len() implies !g1(
                (#[trigger] self.rows@[q]@[j]).0,
            ) by {
                if q != r {
                    assert(self.rows@[q] == s0[q]);
                    assert(!g0(s0[q]@[j].0));
                    assert(c.row_ok(s0.len() as int, q, s0[q]@));
                    assert(row_of(s0[q]@[j].0, s0.len() as int) == q);
                }
            }
        }
    }

    /// Forgets the pages in `ws`, after which `c1` holds of the others.
    fn forget<T>(&mut self, ws: &Vec<(u64, T)>, Ghost(c): Ghost<Part>, Ghost(c1): Ghost<Part>)
        requires
            c.inv(*old(self)),
            c1.s == c.s,
            forall|k: u64, d: Seq<u8>| #[trigger] c.c.ok(k, d) && !among(ws@, k) ==> c1.c.ok(k, d),
        ensures
            c1.inv(*final(self)),
    {
        let mut i: usize = 0;
        let ghost gone = |k: u64| among(ws@.take(0), k) && k as int % SHARDS as int == c.s;
        while i < ws.len()
            invariant
                i <= ws@.len(),
                gone == (|k: u64| among(ws@.take(i as int), k) && k as int % SHARDS as int == c.s),
                c.inv(*self),
                self.without(gone),
            decreases ws@.len() - i,
        {
            let ghost g1 = |k: u64| among(ws@.take(i + 1), k) && k as int % SHARDS as int == c.s;
            let k = ws[i].0;
            proof {
                assert forall|x: u64| #[trigger] g1(x) implies gone(x) || x == k by {
                    let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] ws@.take(i + 1)[j]).0 == x;
                    if j < i {
                        assert(ws@.take(i as int)[j].0 == x);
                    }
                }
            }
            self.drop1(k, Ghost(c), Ghost(gone), Ghost(g1));
            proof {
                gone = g1;
            }
            i += 1;
        }
        proof {
            assert(ws@.take(i as int) =~= ws@);
            assert forall|r: int| 0 <= r < self.rows@.len() implies c1.row_ok(self.rows@.len() as int, r, (#[trigger] self.rows@[r])@) by {
                let row = self.rows@[r]@;
                assert(c.row_ok(self.rows@.len() as int, r, row));
                assert forall|j: int| 0 <= j < row.len() implies c1.c.ok((#[trigger] row[j]).0, row[j].1@) by {
                    assert(!gone(self.rows@[r]@[j].0));
                    assert(c.c.ok(row[j].0, row[j].1@));
                }
            }
        }
    }
}

/// `ws` has page `k`.
pub open spec fn among<T>(ws: Seq<(u64, T)>, k: u64) -> bool {
    exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == k
}

/// The cache.
pub struct Cache {
    parts: Vec<RwLock<Shard, Part>>,
    c: Ghost<Clean>,
}

impl Cache {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        // none only inside `forget` and after `clear`
        &&& self.parts@.len() == SHARDS || self.parts@.len() == 0
        &&& forall|s: int| 0 <= s < self.parts@.len() ==> (#[trigger] self.parts@[s]).pred() == (Part { s, c: self.c@ })
    }

    /// What is promised of a page kept.
    pub closed spec fn clean(&self) -> Clean {
        self.c@
    }

    /// For at least `pages` pages, rounded up to whole rows.
    pub fn new(pages: usize, Ghost(c): Ghost<Clean>) -> (r: Self)
        ensures
            r.clean() == c,
    {
        let n = pages / (SHARDS * WAYS) + 1;
        let mut parts: Vec<RwLock<Shard, Part>> = Vec::new();
        while parts.len() < SHARDS
            invariant
                n > 0,
                parts@.len() <= SHARDS,
                forall|s: int| 0 <= s < parts@.len() ==> (#[trigger] parts@[s]).pred() == (Part { s, c }),
            decreases SHARDS - parts@.len(),
        {
            let ghost p = Part { s: parts@.len() as int, c };
            parts.push(RwLock::new(Shard::new(n, Ghost(p)), Ghost(p)));
        }
        Cache { parts, c: Ghost(c) }
    }

    /// Keeps at least `pages` pages from now on, and forgets those it has.
    pub fn resize(&self, pages: usize) {
        proof {
            use_type_invariant(self);
        }
        let n = pages / (SHARDS * WAYS) + 1;
        for s in 0..self.parts.len()
            invariant
                n > 0,
        {
            proof {
                use_type_invariant(self);
            }
            let new = Shard::new(n, Ghost(self.parts@[s as int].pred()));
            let (_, h) = self.parts[s].acquire_write();
            h.release_write(new);
        }
    }

    /// Gives all its memory back and keeps nothing from now on. `vstd`'s lock does not drop what it holds, so a cache that is only dropped keeps its pages for as long as the program runs.
    pub fn clear(&mut self)
        ensures
            final(self).clean() == old(self).clean(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut parts: Vec<RwLock<Shard, Part>> = Vec::new();
        std::mem::swap(&mut self.parts, &mut parts);
        while parts.len() > 0
            decreases parts@.len(),
        {
            if let Some(l) = parts.pop() {
                let _ = l.into_inner();
            }
        }
    }

    pub fn get(&self, k: u64) -> (r: Option<Arc<Vec<u8>>>)
        ensures
            r matches Some(d) ==> self.clean().ok(k, d@),
    {
        proof {
            use_type_invariant(self);
        }
        let s = (k % SHARDS as u64) as usize;
        if s >= self.parts.len() {
            return None;
        }
        let (mut v, h) = self.parts[s].acquire_write();
        let r = v.find(k, Ghost(self.parts@[s as int].pred()));
        h.release_write(v);
        r
    }

    pub fn take(&self, k: u64, d: Arc<Vec<u8>>)
        requires
            self.clean().ok(k, d@),
    {
        proof {
            use_type_invariant(self);
        }
        let s = (k % SHARDS as u64) as usize;
        if s >= self.parts.len() {
            return;
        }
        let (mut v, h) = self.parts[s].acquire_write();
        v.add(k, d, Ghost(self.parts@[s as int].pred()));
        h.release_write(v);
    }

    /// The pages in `ws` are about to change, after which `c1` holds of the others.
    pub fn forget<T>(&mut self, ws: &Vec<(u64, T)>, Ghost(c1): Ghost<Clean>)
        requires
            forall|k: u64, d: Seq<u8>| #[trigger] old(self).clean().ok(k, d) && !among(ws@, k) ==> c1.ok(k, d),
        ensures
            final(self).clean() == c1,
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost c = self.c@;
        assert(self.clean() == c);
        let mut old: Vec<RwLock<Shard, Part>> = Vec::new();
        std::mem::swap(&mut self.parts, &mut old);
        let ghost o = old@;
        let ghost n = o.len() as int;
        let mut parts: Vec<RwLock<Shard, Part>> = Vec::new();
        // from the last to the first, then turned round
        while old.len() > 0
            invariant
                o.len() == n,
                old@.len() + parts@.len() == n,
                old@ == o.take(old@.len() as int),
                forall|s: int| 0 <= s < n ==> (#[trigger] o[s]).pred() == (Part { s, c }),
                forall|i: int| 0 <= i < parts@.len() ==> (#[trigger] parts@[i]).pred() == (Part { s: n - 1 - i, c: c1 }),
                forall|k: u64, d: Seq<u8>| #[trigger] c.ok(k, d) && !among(ws@, k) ==> c1.ok(k, d),
            decreases old@.len(),
        {
            let ghost s = old@.len() - 1;
            if let Some(l) = old.pop() {
                assert(l == o[s]);
                let mut v = l.into_inner();
                v.forget(ws, Ghost(Part { s, c }), Ghost(Part { s, c: c1 }));
                parts.push(RwLock::new(v, Ghost(Part { s, c: c1 })));
            }
        }
        let mut turned: Vec<RwLock<Shard, Part>> = Vec::new();
        let ghost p = parts@;
        while parts.len() > 0
            invariant
                p.len() == n,
                parts@.len() + turned@.len() == n,
                parts@ == p.take(parts@.len() as int),
                forall|i: int| 0 <= i < n ==> (#[trigger] p[i]).pred() == (Part { s: n - 1 - i, c: c1 }),
                forall|s: int| 0 <= s < turned@.len() ==> (#[trigger] turned@[s]).pred() == (Part { s, c: c1 }),
            decreases parts@.len(),
        {
            let ghost i = parts@.len() - 1;
            if let Some(l) = parts.pop() {
                assert(l == p[i]);
                turned.push(l);
            }
        }
        *self = Cache { parts: turned, c: Ghost(c1) };
    }
}

} // verus!

/// Plain Rust, since Verus lets no destructor take a lock. It calls one function that asks for nothing.
impl Drop for Cache {
    fn drop(&mut self) {
        self.clear();
    }
}
