//! Pages read from the file lately, so that `Vol::read` need not go to the device and check the sum each time. At most
//! `SETS * WAYS` of them: page `k` can only be in set `k` modulo `SETS`, and the one of its set not used for the longest makes
//! room. Reading fills it, through a shared reference, so it is in a lock (`vstd`'s, proved); what the lock promises of its
//! contents, `Clean`, is what a read of the device would have answered.
use crate::redo::*;
use crate::vol::copy;
use db_disk::page::PAGE;
use vstd::prelude::*;
use vstd::rwlock::*;

verus! {

pub const SETS: usize = 256;

pub const WAYS: usize = 8;

type Set1 = Vec<(u64, Vec<u8>)>;

/// The sets, or none if nothing was ever kept. In a set the last is the one used last.
pub struct Kept {
    sets: Vec<Set1>,
}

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
        &&& self.pages[k as int] is None ==> self.faulty
    }

    spec fn row_ok(&self, r: int, row: Seq<(u64, Vec<u8>)>) -> bool {
        &&& row.len() <= WAYS
        &&& forall|i: int| 0 <= i < row.len() ==> (#[trigger] row[i]).0 as int % SETS as int == r
        &&& forall|i: int| 0 <= i < row.len() ==> self.ok((#[trigger] row[i]).0, row[i].1@)
    }

    spec fn all_ok(&self, sets: Seq<Set1>) -> bool {
        &&& sets.len() == 0 || sets.len() == SETS
        &&& forall|r: int| 0 <= r < sets.len() ==> self.row_ok(r, (#[trigger] sets[r])@)
    }
}

impl RwLockPredicate<Kept> for Clean {
    closed spec fn inv(self, v: Kept) -> bool {
        self.all_ok(v.sets@)
    }
}

/// The cache.
pub struct Cache {
    lock: RwLock<Kept, Clean>,
}

impl Kept {
    fn none(Ghost(c): Ghost<Clean>) -> (r: Kept)
        ensures
            c.inv(r),
    {
        Kept { sets: Vec::new() }
    }

    /// Page `k` if it is kept; it is then the one used last.
    fn find(&mut self, k: u64, Ghost(c): Ghost<Clean>) -> (r: Option<Vec<u8>>)
        requires
            c.inv(*old(self)),
        ensures
            c.inv(*final(self)),
            r matches Some(d) ==> c.ok(k, d@),
    {
        if self.sets.len() == 0 {
            return None;
        }
        let r = (k % SETS as u64) as usize;
        let mut row: Set1 = Vec::new();
        self.sets.set_and_swap(r, &mut row);
        let mut found: Option<Vec<u8>> = None;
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
            found = Some(copy(&e.1));
            row.push(e);
        }
        self.sets.set(r, row);
        found
    }

    /// Keeps page `k`, which is not kept.
    fn add(&mut self, k: u64, d: Vec<u8>, Ghost(c): Ghost<Clean>)
        requires
            c.inv(*old(self)),
            c.ok(k, d@),
        ensures
            c.inv(*final(self)),
    {
        if self.sets.len() == 0 {
            while self.sets.len() < SETS
                invariant
                    self.sets@.len() <= SETS,
                    forall|r: int| 0 <= r < self.sets@.len() ==> c.row_ok(r, (#[trigger] self.sets@[r])@),
                decreases SETS - self.sets@.len(),
            {
                self.sets.push(Vec::new());
            }
        }
        let r = (k % SETS as u64) as usize;
        let mut row: Set1 = Vec::new();
        self.sets.set_and_swap(r, &mut row);
        if row.len() >= WAYS {
            row.remove(0);
        }
        row.push((k, d));
        self.sets.set(r, row);
    }

    /// Every page is where it belongs, `c` holds of it, and it is not one of `gone`.
    spec fn without(&self, c: Clean, gone: spec_fn(u64) -> bool) -> bool {
        &&& c.inv(*self)
        &&& forall|r: int, i: int| 0 <= r < self.sets@.len() && 0 <= i < self.sets@[r]@.len() ==> !gone((#[trigger] self.sets@[r]@[i]).0)
    }

    /// Forgets page `k`.
    fn drop1(&mut self, k: u64, Ghost(c): Ghost<Clean>, Ghost(g0): Ghost<spec_fn(u64) -> bool>, Ghost(g1): Ghost<spec_fn(u64) -> bool>)
        requires
            old(self).without(c, g0),
            forall|x: u64| #[trigger] g1(x) ==> g0(x) || x == k,
        ensures
            final(self).without(c, g1),
    {
        if self.sets.len() == 0 {
            return;
        }
        let ghost s0 = self.sets@;
        let r = (k % SETS as u64) as usize;
        let mut row: Set1 = Vec::new();
        self.sets.set_and_swap(r, &mut row);
        assert(row@ == s0[r as int]@);
        assert forall|j: int| 0 <= j < row@.len() implies !g0((#[trigger] row@[j]).0) by {
            assert(row@[j] == s0[r as int]@[j]);
        }
        let mut i: usize = 0;
        while i < row.len()
            invariant
                i <= row@.len(),
                c.row_ok(r as int, row@),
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
        self.sets.set(r, row);
        proof {
            assert forall|q: int, j: int| 0 <= q < self.sets@.len() && 0 <= j < self.sets@[q]@.len() implies !g1(
                (#[trigger] self.sets@[q]@[j]).0,
            ) by {
                if q != r {
                    assert(self.sets@[q] == s0[q]);
                    assert(!g0(s0[q]@[j].0));
                    assert(c.row_ok(q, s0[q]@));
                    assert(s0[q]@[j].0 as int % SETS as int == q);
                }
            }
        }
    }
}

/// `ws` has page `k`.
pub open spec fn among(ws: Seq<(u64, Vec<u8>)>, k: u64) -> bool {
    exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == k
}

impl Cache {
    /// What is promised of a page kept.
    pub closed spec fn clean(&self) -> Clean {
        self.lock.pred()
    }

    pub fn new(Ghost(c): Ghost<Clean>) -> (r: Self)
        ensures
            r.clean() == c,
    {
        Cache { lock: RwLock::new(Kept::none(Ghost(c)), Ghost(c)) }
    }

    pub fn get(&self, k: u64) -> (r: Option<Vec<u8>>)
        ensures
            r matches Some(d) ==> self.clean().ok(k, d@),
    {
        let ghost c = self.clean();
        let (mut v, h) = self.lock.acquire_write();
        let r = v.find(k, Ghost(c));
        h.release_write(v);
        r
    }

    pub fn put(&self, k: u64, d: &Vec<u8>)
        requires
            self.clean().ok(k, d@),
    {
        let ghost c = self.clean();
        let d = copy(d);
        let (mut v, h) = self.lock.acquire_write();
        v.add(k, d, Ghost(c));
        h.release_write(v);
    }

    /// The pages in `ws` are about to change, after which `c1` holds of the others.
    pub fn forget(&mut self, ws: &Vec<(u64, Vec<u8>)>, Ghost(c1): Ghost<Clean>)
        requires
            forall|k: u64, d: Seq<u8>| #[trigger] old(self).clean().ok(k, d) && !among(ws@, k) ==> c1.ok(k, d),
        ensures
            final(self).clean() == c1,
    {
        let ghost c = self.clean();
        let (mut v, h) = self.lock.acquire_write();
        h.release_write(Kept::none(Ghost(c)));
        let mut i: usize = 0;
        let ghost gone = |k: u64| among(ws@.take(0), k);
        while i < ws.len()
            invariant
                i <= ws@.len(),
                gone == (|k: u64| among(ws@.take(i as int), k)),
                v.without(c, gone),
            decreases ws@.len() - i,
        {
            let ghost g1 = |k: u64| among(ws@.take(i + 1), k);
            proof {
                assert forall|x: u64| #[trigger] g1(x) implies gone(x) || x == ws@[i as int].0 by {
                    let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] ws@.take(i + 1)[j]).0 == x;
                    if j < i {
                        assert(ws@.take(i as int)[j].0 == x);
                    }
                }
            }
            v.drop1(ws[i].0, Ghost(c), Ghost(gone), Ghost(g1));
            proof {
                gone = g1;
            }
            i += 1;
        }
        proof {
            assert(ws@.take(i as int) =~= ws@);
            assert forall|r: int| 0 <= r < v.sets@.len() implies c1.row_ok(r, (#[trigger] v.sets@[r])@) by {
                let row = v.sets@[r]@;
                assert(c.row_ok(r, row));
                assert forall|j: int| 0 <= j < row.len() implies c1.ok((#[trigger] row[j]).0, row[j].1@) by {
                    assert(!gone(v.sets@[r]@[j].0));
                    assert(c.ok(row[j].0, row[j].1@));
                }
            }
        }
        self.lock = RwLock::new(v, Ghost(c1));
    }
}

} // verus!
