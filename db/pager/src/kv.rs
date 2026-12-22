//! `TreeKv`: the ordered map on disk. One tree on the pager's pages, one page transaction per batch.
use crate::pager::*;
#[allow(unused_imports)]
use crate::redo::*;
#[allow(unused_imports)]
use crate::vol::*;
use db_disk::disk::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::lift::*;
use dbspec::seams::*;
use dbtree::big::BigTree;
#[cfg(verus_only)]
use dbtree::big::{heavy, holds, lemma_batch_len, lemma_frame, lemma_heavy, lemma_heavy_add, lemma_unique, len_at, small};
use dbtree::btree::Error;
#[cfg(verus_only)]
use dbtree::btree::{inset, lg, upto};
#[allow(unused_imports)]
#[cfg(verus_only)]
use dbtree::chain::pages_for;
#[allow(unused_imports)]
use dbtree::store::PageStore;
#[cfg(verus_only)]
use dbtree::check::yes;
#[cfg(verus_only)]
use dbtree::tree::{same, step, Pages};
use vstd::prelude::*;

verus! {

// --- what the pages mean ---

/// The pages `s` are a database holding `m`: page 0 and the free list are well formed, and the pages in use, all of them,
/// are a tree of exactly the entries `m`. So no page is lost.
pub open spec fn is_db(s: Pgs, a: Meta, fl: Seq<u64>, foot: Set<u64>, m: KvMap) -> bool {
    &&& formed(s, a, fl)
    &&& holds(used_map(s, a, fl), a.root, m, foot)
    &&& forall|x: u64| #[trigger] used(a, fl, x) <==> foot.contains(x)
}

pub open spec fn has_db(s: Pgs, m: KvMap) -> bool {
    exists|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m)
}

/// The map the pages hold, if they hold one.
pub open spec fn map_of() -> spec_fn(Pgs) -> Option<KvMap> {
    |s: Pgs|
        if exists|m: KvMap| #[trigger] has_db(s, m) {
            Some(choose|m: KvMap| #[trigger] has_db(s, m))
        } else {
            None
        }
}

proof fn lemma_db_trim(s: Pgs, m: KvMap)
    ensures
        has_db(trim(s), m) == has_db(s, m),
{
    hide(formed);
    hide(trim);
    hide(used_map);
    hide(holds);
    assert forall|a: Meta, fl: Seq<u64>, foot: Set<u64>| is_db(trim(s), a, fl, foot, m) == #[trigger] is_db(s, a, fl, foot, m) by {
        lemma_formed_trim(s, a, fl);
    }
    if has_db(trim(s), m) {
        let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(trim(s), a, fl, foot, m);
        assert(is_db(s, a, fl, foot, m));
    }
    if has_db(s, m) {
        let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m);
        assert(is_db(trim(s), a, fl, foot, m));
    }
}

/// Pages that do not count change nothing.
pub proof fn lemma_map_trim(s: Pgs)
    requires
        s.len() <= u64::MAX,
    ensures
        map_of()(trim(s)) == map_of()(s),
{
    hide(has_db);
    hide(trim);
    lemma_trim(s);
    let t = trim(s);
    if exists|m: KvMap| #[trigger] has_db(s, m) {
        let m = choose|m: KvMap| #[trigger] has_db(s, m);
        lemma_db_trim(s, m);
        lemma_map_of(s, m);
        lemma_map_of(t, m);
    } else {
        assert forall|m: KvMap| !#[trigger] has_db(t, m) by {
            lemma_db_trim(s, m);
        }
    }
}

/// The maps recovery may return after a crash at `m`; `None`: it may find no database.
pub open spec fn recovers_to(m: Media) -> ISet<Option<KvMap>> {
    lift_set(outcomes(m), map_of())
}

/// Opening after a crash at `n` returns something, and whatever it returns, opening after one at `m` could have returned.
pub open spec fn no_worse(m: Media, n: Media) -> bool {
    &&& possible(recovers_to(n))
    &&& forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> recovers_to(m).contains(r)
}

/// `open` took the device from `a` to `b`: the state it is left in is no worse than the one before, nor is any on the way.
pub open spec fn none_worse(a: DiskState, b: DiskState) -> bool {
    &&& a.trace.len() <= b.trace.len()
    &&& no_worse(a.media, b.media)
    &&& forall|k: int| a.trace.len() <= k < b.trace.len() ==> no_worse(a.media, #[trigger] b.trace[k])
}

proof fn lemma_no_worse(n: Media, m0: Media)
    requires
        no_new(n, m0),
    ensures
        no_worse(m0, n),
{
    lemma_lift_possible(outcomes(n), map_of());
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m0).contains(r) by {
        let x = choose|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) && then(x, map_of()) == r;
        assert(outcomes(m0).contains(x));
    }
}

proof fn lemma_none_worse(a: DiskState, b: DiskState)
    requires
        opened(a, b),
    ensures
        none_worse(a, b),
{
    reveal(opened);
    lemma_no_worse(b.media, a.media);
    assert forall|k: int| a.trace.len() <= k < b.trace.len() implies no_worse(a.media, #[trigger] b.trace[k]) by {
        lemma_no_worse(b.trace[k], a.media);
    }
}

/// Every page that holds something.
spec fn all_pages(s: Pgs) -> Pages {
    Map::new(below(s.len()).filter(|x: u64| s[x as int] is Some), |x: u64| s[x as int]->0)
}

proof fn lemma_all(s: Pgs, a: Meta, fl: Seq<u64>, foot: Set<u64>, m: KvMap)
    requires
        is_db(s, a, fl, foot, m),
        s.len() <= u64::MAX,
    ensures
        holds(all_pages(s), a.root, m, foot),
{
    let (p, q) = (used_map(s, a, fl), all_pages(s));
    lemma_used_map(s, a, fl);
    assert forall|x: u64| #[trigger] foot.contains(x) implies same(p, q, x) by {
        assert(used(a, fl, x));
        lemma_below(s.len(), x);
        assert(q.contains_key(x));
    }
    lemma_frame(p, q, a.root, m, foot);
}

/// Pages hold at most one map.
pub proof fn lemma_map_of(s: Pgs, m: KvMap)
    requires
        has_db(s, m),
        s.len() <= u64::MAX,
    ensures
        map_of()(s) == Some(m),
{
    let n = choose|n: KvMap| #[trigger] has_db(s, n);
    let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m);
    let (b, gl, goot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, n);
    lemma_meta_inj(a, b);
    lemma_all(s, a, fl, foot, m);
    lemma_all(s, b, gl, goot, n);
    lemma_unique(all_pages(s), a.root, m, foot, n, goot);
}

/// A crash that strikes again before anything was written leads nowhere the first could not.
pub proof fn lemma_restart(m: Media, n: Media)
    requires
        m.crashes_to(n),
    ensures
        no_worse(m, n),
{
    lemma_cur_image(n);
    lemma_possible(n);
    lemma_lift_possible(outcomes(n), map_of());
    assert forall|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) implies outcomes(m).contains(x) by {
        let img = choose|img: Image| #[trigger] n.crash_image(img) && rec(img, x);
        lemma_crash_again(m, n, img);
    }
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m).contains(r) by {
        let x = choose|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) && then(x, map_of()) == r;
        assert(outcomes(m).contains(x));
    }
}

// --- the map ---

pub struct TreeKv<D: Disk> {
    p: Pager<D>,
    t: BigTree,
    /// What a crash returns to.
    s: Ghost<KvMap>,
}

impl<D: Disk> TreeKv<D> {
    /// The tree is in the pages in use, and is all of them.
    spec fn seated(&self) -> bool {
        &&& self.t.root() == self.p.meta().root
        &&& self.t.inv(self.p.live())
        &&& forall|x: u64| #[trigger] used(self.p.meta(), self.p.free_list(), x) <==> self.t.foot@.contains(x)
    }

    /// The device. Its `trace` is the past: every state it was in.
    pub closed spec fn dev(&self) -> DiskState {
        self.p.dev()
    }

    /// The device may fail. A read that fails means it did.
    pub closed spec fn faulty(&self) -> bool {
        self.p.faulty()
    }

    pub proof fn lemma_dev(&self)
        requires
            self.wf(),
        ensures
            self.dead() == self.dev().dead,
            self.dev().trace.len() > 0,
            self.dev().trace.last() == self.dev().media,
    {
        self.p.lemma_dev();
    }

    /// Pages in memory between two calls, besides the at most `SETS * WAYS` of the cache (`cache`).
    pub closed spec fn held(&self) -> nat {
        self.p.held()
    }

    /// Blocks the empty log has room for: `log - 1`, for a database created with `log`.
    pub closed spec fn log_blocks(&self) -> nat {
        self.p.log_blocks()
    }

    /// Memory does not grow with the file.
    pub proof fn lemma_held(&self)
        requires
            self.wf(),
            !self.dead(),
        ensures
            self.held() <= self.log_blocks(),
    {
        self.p.lemma_held();
        self.p.lemma_pending();
    }

    pub proof fn lemma_hist(&self)
        ensures
            self.hist() == self.dev().trace.map_values(|m: Media| recovers_to(m)),
    {
        self.p.lemma_past();
        assert(self.hist() =~= self.dev().trace.map_values(|m: Media| recovers_to(m)));
    }

    /// `Kv::get`, and how many pages it read.
    pub fn get_counted(&self, k: &[u8]) -> (r: (Result<Option<Vec<u8>>, DbError>, Ghost<nat>))
        requires
            self.wf(),
            !self.dead(),
        ensures
            r.0 matches Ok(None) ==> !self.view().contains_key(k@),
            r.0 matches Ok(Some(v)) ==> self.view().contains_pair(k@, v@),
            r.0 is Err ==> self.faulty(),
            r.1@ <= lg(self.view().len()) + 1 + pages_for(len_at(self.view(), k@)),
    {
        let mut s = Reader::new(&self.p);
        let r = self.t.get(&mut s, k);
        (r, Ghost(s.reads()))
    }

    /// `Kv::seek`, and how many pages it read: two at most on each level, and those of the value found.
    pub fn seek_counted(&self, from: &[u8]) -> (r: (Result<Option<(Vec<u8>, Vec<u8>)>, DbError>, Ghost<nat>))
        requires
            self.wf(),
            !self.dead(),
        ensures
            r.0 matches Ok(o) ==> is_seek(pair_view(o), self.view(), from@) && r.1@ <= descents(self.view().len(), 1) + (if o is Some {
                pages_for((o->0).1@.len())
            } else {
                0
            }),
            r.0 is Err ==> self.faulty(),
            r.0 is Err ==> forall|c: nat| #[trigger] small(self.view(), c) ==> r.1@ <= descents(self.view().len(), 1) + c,
    {
        let mut s = Reader::new(&self.p);
        let r = self.t.first(&mut s, from);
        proof {
            lemma_descents(self.t@.len(), 1, 1);
        }
        (r, Ghost(s.reads()))
    }

    /// `Kv::scan`, and how many pages it read: a descent for each leaf, of which each but the last gives an entry, and the pages
    /// of the values found.
    pub fn scan_counted(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: (Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>, Ghost<nat>))
        requires
            self.wf(),
            !self.dead(),
        ensures
            r.0 matches Ok(s) ==> is_scan(pairs_view(s@), self.view(), lo@, opt_view(hi)) && r.1@ <= descents(self.view().len(), s@.len() + 1)
                + heavy(pairs_view(s@)),
            r.0 is Err ==> self.faulty(),
            forall|c: nat| #[trigger] small(self.view(), c) ==> r.1@ <= descents(self.view().len(), self.view().len() + 1) + 2 * (
            self.view().len() * c),
    {
        let mut s = Reader::new(&self.p);
        let ghost n = self.t@.len();
        let b = match self.t.scan(&mut s, lo, hi) {
            Ok(b) => b,
            Err(e) => {
                proof {
                    lemma_descents(n, 1, n + 1);
                    lemma_twice(n);
                }
                return (Err(e), Ghost(s.reads()));
            },
        };
        let mut all = b.entries;
        let mut next = b.next;
        proof {
            lemma_batch_len(pairs_view(all@), self.t@, lo@, upto(next, opt_view(hi)));
            lemma_descents(n, 1, all@.len() + if next is Some { 0nat } else { 1 });
        }
        while let Some(from) = next
            invariant
                s.wf(),
                s.pages() == self.p.live(),
                s.base() == self.p.faulty(),
                self.t.inv(self.p.live()),
                is_scan(pairs_view(all@), self.t@, lo@, upto(next, opt_view(hi))),
                all@.len() <= self.t@.len() == n,
                s.reads() <= descents(n, all@.len() + if next is Some { 0nat } else { 1 }) + heavy(pairs_view(all@)),
                next matches Some(n) ==> lex_lt(lo@, n@) && (opt_view(hi) matches Some(t) ==> lex_lt(n@, t)),
            ensures
                is_scan(pairs_view(all@), self.t@, lo@, opt_view(hi)),
                s.reads() <= descents(n, all@.len() + 1) + heavy(pairs_view(all@)),
            decreases self.t@.len() - all@.len() + if next is Some { 1int } else { 0 },
        {
            let ghost l0 = all@.len();
            proof {
                lemma_descents_step(n, l0);
            }
            let mut b = match self.t.scan(&mut s, from.as_slice(), hi) {
                Ok(b) => b,
                Err(e) => {
                    proof {
                        lemma_descents(n, l0 + 1, n + 1);
                        assert forall|c: nat| #[trigger] small(self.t@, c) implies heavy(pairs_view(all@)) <= n * c by {
                            lemma_scan_heavy(pairs_view(all@), self.t@, lo@, Some(from@), c);
                        }
                    }
                    return (Err(e), Ghost(s.reads()));
                },
            };
            let ghost (x, y, e) = (pairs_view(all@), pairs_view(b.entries@), upto(b.next, opt_view(hi)));
            all.append(&mut b.entries);
            next = b.next;
            proof {
                assert(pairs_view(all@) =~= x + y);
                lemma_heavy_add(x, y);
                lemma_scan_join(x, y, self.t@, lo@, from@, e);
                lemma_batch_len(pairs_view(all@), self.t@, lo@, e);
                lemma_descents(n, l0 + 1, all@.len() + if next is Some { 0nat } else { 1 });
                if next is Some {
                    lemma_lex_trans(lo@, from@, next->0@);
                }
            }
        }
        proof {
            lemma_descents(n, all@.len() + 1, n + 1);
            lemma_twice(n);
            assert forall|c: nat| #[trigger] small(self.t@, c) implies heavy(pairs_view(all@)) <= n * c by {
                lemma_scan_heavy(pairs_view(all@), self.t@, lo@, opt_view(hi), c);
            }
        }
        (Ok(all), Ghost(s.reads()))
    }

    /// One write of the batch.
    fn write1(&mut self, w: &WriteV) -> (r: Result<(), DbError>)
        requires
            old(self).p.wf(),
            old(self).seated(),
        ensures
            final(self).p.wf(),
            final(self).p.base() == old(self).p.base(),
            final(self).s == old(self).s,
            r is Ok ==> final(self).seated() && final(self).t@ == apply1(old(self).t@, write_view(*w)),
    {
        let ghost o = *self;
        let r = match &w.1 {
            Some(v) => match self.t.put(&mut self.p, w.0.as_slice(), v) {
                Ok(_) => Ok(()),
                Err(Error::TooBig) => Err(DbError::TooBig),
                Err(Error::Store(e)) => Err(e),
            },
            None => match self.t.delete(&mut self.p, w.0.as_slice()) {
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            },
        };
        proof {
            if r is Ok {
                lemma_seats(o.p, self.p, o.t.foot@, self.t.foot@);
            }
        }
        r
    }

    /// Commits the writes made since `o`, or goes back to it.
    fn finish(&mut self, old_t: BigTree, Ghost(o): Ghost<Self>) -> (r: Result<bool, DbError>)
        requires
            o.wf(),
            !o.dead(),
            old_t == o.t,
            old(self).p.wf(),
            old(self).seated(),
            old(self).p.base() == o.p.base(),
            old(self).s == o.s,
        ensures
            final(self).wf(),
            atomic(o.hist(), final(self).hist(), o.s@, o.t@),
            r matches Ok(flushed) ==> {
                &&& !final(self).dead()
                &&& final(self).t@ == old(self).t@
                &&& flushed ==> final(self).s@ == o.t@
                &&& !flushed ==> final(self).s@ == o.s@ && final(self).hist() == o.hist()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| !(e is Io) && !final(self).dead() && final(self).t@ == o.t@ && final(self).s@ == o.s@ && final(self).hist() == o.hist()
            },
    {
        hide(trim);
        hide(map_of);
        let ghost before = *self;
        proof {
            o.lemma_view();
            self.p.lemma_target();
            assert(is_db(self.p.target(), self.p.meta(), self.p.free_list(), self.t.foot@, self.t@));
            lemma_map_of(self.p.target(), self.t@);
        }
        let r = self.p.commit();
        proof {
            lemma_lift_atomic(o.p.hist(), self.p.hist(), map_of(), o.p.safe(), trim(o.p.pgs()), o.s@, o.t@);
        }
        match r {
            Ok(flushed) => {
                if flushed {
                    self.s = Ghost(o.t@);
                }
                proof {
                    let (p1, p) = (before.p, self.p);
                    lemma_used_map(p1.now(), p1.meta(), p1.free_list());
                    lemma_used_map(p.now(), p.meta(), p.free_list());
                    assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> self.t.foot@.contains(x) by {
                        assert(p.live().contains_key(x) <==> used(p.meta(), p.free_list(), x));
                        assert(p1.live().contains_key(x) <==> used(p1.meta(), p1.free_list(), x));
                    }
                }
                Ok(flushed)
            },
            Err(DbError::Io) => Err(DbError::Io),
            Err(e) => {
                self.t = old_t;
                proof {
                    lemma_back(&o, self);
                }
                Err(e)
            },
        }
    }

    proof fn lemma_view(&self)
        requires
            self.p.inv(),
            !self.p.dead(),
            self.p.clean(),
            self.seated(),
        ensures
            map_of()(self.p.pgs()) == Some(self.t@),
            map_of()(trim(self.p.pgs())) == Some(self.t@),
    {
        self.p.lemma_clean();
        assert(is_db(self.p.pgs(), self.p.meta(), self.p.free_list(), self.t.foot@, self.t@));
        lemma_map_of(self.p.pgs(), self.t@);
        lemma_map_trim(self.p.pgs());
    }

    /// A new, empty database on `dev`, `log` blocks of which are the log. Nothing is promised about a crash before it returns.
    pub fn create(dev: D, log: u64) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(k) ==> k.wf() && !k.dead() && k.view() == KvMap::empty() && k.synced() == k.view(),
    {
        let mut p = Pager::create(dev, log)?;
        let ghost p0 = p;
        let t = BigTree::create(&mut p)?;
        let ghost p1 = p;
        p.set_root(t.t.root);
        let ghost p2 = p;
        p.commit()?;
        let ghost p3 = p;
        p.sync()?;
        proof {
            let none = Set::<u64>::empty();
            lemma_used_map(p0.now(), p0.meta(), p0.free_list());
            assert(step(p0.live(), p1.live(), dbtree::chain::nothing(), inset(t.foot@)));
            assert forall|x: u64| #[trigger] inset(none)(x) == dbtree::chain::nothing()(x) by {}
            assert(step(p0.live(), p1.live(), inset(none), inset(t.foot@)));
            lemma_seats(p0, p1, none, t.foot@);
            lemma_used_map(p1.now(), p1.meta(), p1.free_list());
            lemma_used_map(p.now(), p.meta(), p.free_list());
            assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x) by {
                assert(p.live().contains_key(x) <==> used(p.meta(), p.free_list(), x));
                assert(p1.live().contains_key(x) <==> used(p1.meta(), p1.free_list(), x));
            }
        }
        let k = TreeKv { p, t, s: Ghost(t@) };
        proof {
            k.lemma_view();
        }
        Ok(k)
    }

    /// Opens whatever the device holds. A call that returns `Ok` found a whole database: page 0, the free list, every node
    /// of the tree, and no page unaccounted for. If every outcome of a crash at this device is a database, one of them
    /// is returned, and no crash meanwhile, or after this failed, adds another. If not, the device holds bytes this code did
    /// not leave, and the map returned is what a crash there could give (a `faulty` device, which may answer a read with
    /// different bytes each time, aside); what was taken from the pages has been written back, so it stays that.
    /// Reads every page in use, and writes it if it is not in the log; `open_known` does not.
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(k) ==> {
                let s = recovers_to(dev@.media);
                &&& k.wf()
                &&& !k.dead()
                &&& k.synced() == k.view()
                &&& k.faulty() == dev@.faulty
                &&& !k.faulty() || !s.contains(None) ==> s.contains(Some(k.view()))
                &&& !s.contains(None) ==> none_worse(dev@, k.dev())
            },
            r matches Err(e) ==> {
                &&& !recovers_to(dev@.media).contains(None) ==> none_worse(dev@, e.dev@)
                &&& dev@.faulty || recovers_to(dev@.media).contains(None) || dev@.blocks() > usize::MAX
            },
    {
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        proof {
            if !recovers_to(m0).contains(None) {
                lemma_all_formed(m0);
            }
        }
        let (p, av) = match Pager::open_checked(dev) {
            Ok(x) => x,
            Err(e) => {
                proof {
                    if !recovers_to(m0).contains(None) {
                        lemma_none_worse(d0, e.dev@);
                    }
                }
                return Err(e);
            },
        };
        let ghost s = p.pgs();
        proof {
            p.lemma_clean();
            lemma_map_trim(s);
            if after_crash(m0, Some(trim(s))) {
                assert(outcomes(m0).contains(Some(trim(s))));
                assert(recovers_to(m0).contains(then(Some(trim(s)), map_of())));
            }
            if !recovers_to(m0).contains(None) {
                lemma_none_worse(d0, p.dev());
            }
        }
        let t = match whole(&p, av) {
            Ok(t) => t,
            Err(err) => return Err(NotOpened { err, dev: p.close() }),
        };
        let k = TreeKv { p, t, s: Ghost(t@) };
        proof {
            k.lemma_view();
            assert(then(Some(trim(s)), map_of()) == Some(k.t@));
        }
        Ok(k)
    }

    /// `open` for a device that is known to hold a database after any crash, which the caller has proved: it reads the log and
    /// page 0 and nothing else. `dbkv::db::theorem` and the lemmas after it give the precondition.
    pub fn open_known(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            !recovers_to(dev@.media).contains(None),
        ensures
            r matches Ok(k) ==> {
                &&& k.wf()
                &&& !k.dead()
                &&& k.synced() == k.view()
                &&& recovers_to(dev@.media).contains(Some(k.view()))
                &&& none_worse(dev@, k.dev())
            },
            r matches Err(e) ==> none_worse(dev@, e.dev@),
    {
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        proof {
            lemma_all_formed(m0);
        }
        let p = match Pager::open(dev) {
            Ok(p) => p,
            Err(e) => {
                proof {
                    lemma_none_worse(d0, e.dev@);
                }
                return Err(e);
            },
        };
        let ghost s = p.pgs();
        let ghost m = choose|m: KvMap| #[trigger] has_db(s, m);
        let ghost (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m);
        proof {
            p.lemma_clean();
            lemma_map_trim(s);
            assert(outcomes(m0).contains(Some(trim(s))));
            if map_of()(s) is None {
                assert(then(Some(trim(s)), map_of()) == None::<KvMap>);
                assert(recovers_to(m0).contains(None));
            }
            assert(has_db(s, m));
            p.lemma_clean();
            lemma_meta_inj(a, p.meta());
            lemma_free_unique(s, a, fl, p.free_list());
        }
        let t = BigTree::open(p.root(), Ghost(p.live()), Ghost(m), Ghost(foot));
        let k = TreeKv { p, t, s: Ghost(t@) };
        proof {
            k.lemma_view();
            assert(then(Some(trim(s)), map_of()) == Some(k.t@));
            lemma_none_worse(d0, k.dev());
        }
        Ok(k)
    }
}

/// The tree of the committed state, if the pages in use, those `av` says yes to, are one and nothing else.
fn whole<D: Disk>(p: &Pager<D>, av: Vec<bool>) -> (r: Result<BigTree, DbError>)
    requires
        p.inv(),
        !p.dead(),
        p.clean(),
        forall|x: u64| #[trigger] yes(av@, x) <==> used(p.meta(), p.free_list(), x),
    ensures
        r matches Ok(t) ==> {
            &&& t.root() == p.meta().root
            &&& t.inv(p.live())
            &&& forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x)
        },
        r is Err ==> p.faulty() || map_of()(p.pgs()) is None,
{
    let mut av = av;
    let ghost s = p.pgs();
    let ghost a = av@;
    proof {
        p.lemma_clean();
        lemma_used_map(p.now(), p.meta(), p.free_list());
        assert forall|x: u64| #[trigger] yes(a, x) implies p.live().contains_key(x) by {
            assert(used(p.meta(), p.free_list(), x));
        }
        if map_of()(s) is Some {
            let m = choose|m: KvMap| #[trigger] has_db(s, m);
            let (b, fl, foot) = choose|b: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, b, fl, foot, m);
            lemma_meta_inj(b, p.meta());
            lemma_free_unique(s, b, fl, p.free_list());
            assert(holds(p.live(), p.meta().root, m, foot));
            assert forall|x: u64| #[trigger] foot.contains(x) <==> yes(a, x) by {
                assert(used(p.meta(), p.free_list(), x) <==> yes(a, x));
            }
        }
    }
    let root = p.root();
    let mut rd = Reader::new(p);
    let t = match dbtree::big::check(&mut rd, root, &mut av)? {
        Some(t) => t,
        None => return Err(DbError::Corrupt),
    };
    proof {
        if map_of()(s) is Some {
            let m = choose|m: KvMap| #[trigger] has_db(s, m);
            let (b, fl, foot) = choose|b: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, b, fl, foot, m);
            lemma_unique(p.live(), root, m, foot, t@, t.foot@);
            assert forall|x: u64| !yes(av@, x) by {
                assert(inset(t.foot@)(x) <==> foot.contains(x));
            }
        }
    }
    if !dbtree::check::none(&av) {
        return Err(DbError::Corrupt);
    }
    proof {
        assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x) by {
            assert(yes(a, x) <==> used(p.meta(), p.free_list(), x));
            assert(!yes(av@, x));
            assert(inset(t.foot@)(x) <==> t.foot@.contains(x));
        }
    }
    Ok(t)
}

proof fn lemma_all_formed(m0: Media)
    requires
        !recovers_to(m0).contains(None),
    ensures
        all_formed(m0),
{
    assert forall|r: Option<Pgs>| #[trigger] after_crash(m0, r) implies r is Some && is_formed(r->0) by {
        assert(outcomes(m0).contains(r));
        if r is None || map_of()(r->0) is None {
            assert(then(r, map_of()) == None::<KvMap>);
            assert(recovers_to(m0).contains(None));
        }
        let m = choose|m: KvMap| #[trigger] has_db(r->0, m);
        let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(r->0, a, fl, foot, m);
        assert(formed(r->0, a, fl));
    }
}

/// A step of the tree that owns all pages in use leaves it owning all of them.
proof fn lemma_seats<D: Disk>(p0: Pager<D>, p1: Pager<D>, a: Set<u64>, b: Set<u64>)
    requires
        step(p0.live(), p1.live(), inset(a), inset(b)),
        forall|x: u64| #[trigger] used(p0.meta(), p0.free_list(), x) <==> a.contains(x),
    ensures
        forall|x: u64| #[trigger] used(p1.meta(), p1.free_list(), x) <==> b.contains(x),
{
    lemma_used_map(p0.now(), p0.meta(), p0.free_list());
    lemma_used_map(p1.now(), p1.meta(), p1.free_list());
    assert forall|x: u64| #[trigger] used(p1.meta(), p1.free_list(), x) <==> b.contains(x) by {
        assert(p1.live().contains_key(x) <==> used(p1.meta(), p1.free_list(), x));
        assert(p0.live().contains_key(x) <==> used(p0.meta(), p0.free_list(), x));
        assert(inset(b)(x) <==> b.contains(x));
        assert(inset(a)(x) <==> a.contains(x));
    }
}

/// A dropped transaction leaves the map as before it.
proof fn lemma_back<D: Disk>(o: &TreeKv<D>, n: &TreeKv<D>)
    requires
        o.wf(),
        !o.dead(),
        n.p.inv(),
        !n.p.dead(),
        n.p.clean(),
        n.p.pgs() == o.p.pgs(),
        n.p.safe() == o.p.safe(),
        n.p.hist() == o.p.hist(),
        n.t == o.t,
        n.s == o.s,
    ensures
        n.wf(),
        !n.dead(),
        n.view() == o.view(),
        n.hist() == o.hist(),
{
    o.p.lemma_clean();
    n.p.lemma_clean();
    lemma_meta_inj(o.p.meta(), n.p.meta());
    lemma_free_unique(o.p.pgs(), o.p.meta(), o.p.free_list(), n.p.free_list());
}

/// Page reads of `k` descents in a tree of `n` entries, each to a leaf and perhaps on to the next.
pub open spec fn descents(n: nat, k: nat) -> nat {
    k * (2 * lg(n) + 2)
}

proof fn lemma_descents(n: nat, j: nat, k: nat)
    requires
        j <= k,
    ensures
        descents(n, j) <= descents(n, k),
        descents(n, 1) == 2 * lg(n) + 2,
{
    let d = 2 * lg(n) + 2;
    assert(j * d <= k * d) by (nonlinear_arith)
        requires
            j <= k,
            0 <= d,
    ;
}

proof fn lemma_descents_step(n: nat, k: nat)
    ensures
        descents(n, k + 1) == descents(n, k) + 2 * lg(n) + 2,
{
    let d = 2 * lg(n) + 2;
    assert((k + 1) * d == k * d + d) by (nonlinear_arith);
}

proof fn lemma_twice(n: nat)
    ensures
        forall|c: nat| 0 <= #[trigger] (n * c),
{
    assert forall|c: nat| 0 <= #[trigger] (n * c) by {
        assert(0 <= n * c) by (nonlinear_arith);
    }
}

/// The values of a range weigh no more than all entries of the heaviest kind.
proof fn lemma_scan_heavy(s: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, hi: Option<Bytes>, c: nat)
    requires
        is_scan(s, m, lo, hi),
        small(m, c),
    ensures
        heavy(s) <= m.len() * c,
{
    lemma_batch_len(s, m, lo, hi);
    lemma_heavy(s, m, c);
    assert(s.len() * c <= m.len() * c) by (nonlinear_arith)
        requires
            s.len() <= m.len(),
    ;
}

/// `[lo, mid)` and then `[mid, hi)`.
proof fn lemma_scan_join(x: Seq<(Bytes, Bytes)>, y: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, mid: Bytes, hi: Option<Bytes>)
    requires
        is_scan(x, m, lo, Some(mid)),
        is_scan(y, m, mid, hi),
        lex_lt(lo, mid),
        hi matches Some(h) ==> lex_lt(mid, h),
    ensures
        is_scan(x + y, m, lo, hi),
{
    let s = x + y;
    assert forall|i: int| 0 <= i < s.len() implies in_range((#[trigger] s[i]).0, lo, hi) && m.contains_pair(s[i].0, s[i].1) by {
        let k = s[i].0;
        if i < x.len() {
            assert(s[i] == x[i]);
            if let Some(h) = hi {
                lemma_lex_trans(k, mid, h);
            }
        } else {
            assert(s[i] == y[i - x.len()]);
            if k != mid {
                lemma_lex_trans(lo, mid, k);
            }
        }
    }
    assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() implies lex_lt(s[i].0, s[j].0) by {
        if j < x.len() {
            assert(lex_lt(x[i].0, x[j].0));
        } else if i >= x.len() {
            assert(lex_lt(y[i - x.len()].0, y[j - x.len()].0));
        } else {
            assert(in_range(x[i].0, lo, Some(mid)));
            assert(in_range(y[j - x.len()].0, mid, hi));
            if s[j].0 != mid {
                lemma_lex_trans(s[i].0, mid, s[j].0);
            }
        }
    }
    assert forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, lo, hi) implies exists|i: int|
        0 <= i < s.len() && (#[trigger] s[i]).0 == k by {
        lemma_lex_total(k, mid);
        if lex_lt(k, mid) {
            assert(in_range(k, lo, Some(mid)));
            let i = choose|i: int| 0 <= i < x.len() && (#[trigger] x[i]).0 == k;
            assert(s[i].0 == k);
        } else {
            assert(in_range(k, mid, hi));
            let i = choose|i: int| 0 <= i < y.len() && (#[trigger] y[i]).0 == k;
            assert(s[x.len() + i].0 == k);
        }
    }
}

impl<D: Disk> Kv for TreeKv<D> {
    closed spec fn wf(&self) -> bool {
        &&& self.p.inv()
        &&& !self.p.dead() ==> self.p.clean() && self.seated() && map_of()(self.p.safe()) == Some(self.s@)
    }

    closed spec fn view(&self) -> KvMap {
        self.t@
    }

    closed spec fn synced(&self) -> KvMap {
        self.s@
    }

    closed spec fn hist(&self) -> History<KvMap> {
        lift(self.p.hist(), map_of())
    }

    closed spec fn dead(&self) -> bool {
        self.p.dead()
    }

    proof fn lemma_wf(&self) {
        self.p.lemma_durable();
        lemma_lift_durable(self.p.hist(), map_of(), self.p.safe(), self.s@);
    }

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        self.get_counted(k).0
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        self.scan_counted(lo, hi).0
    }

    fn seek(&self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        self.seek_counted(from).0
    }

    fn append(&mut self, ws: &Vec<WriteV>) -> (r: Result<bool, DbError>) {
        let ghost o = *self;
        let ghost (all, m0) = (writes_view(ws@), self.t@);
        let ghost base = self.p.base();
        let old_t = self.t.save();
        proof {
            self.p.lemma_clean();
            assert(all.take(0) =~= Seq::empty());
            assert(old_t == o.t);
        }
        let mut i: usize = 0;
        while i < ws.len()
            invariant
                i <= ws@.len(),
                all == writes_view(ws@),
                self.p.wf(),
                self.p.base() == base,
                self.seated(),
                self.t@ == apply(m0, all.take(i as int)),
                self.s == o.s,
                old_t == o.t,
                o.wf(),
                !o.dead(),
                base == o.p.base(),
                *old(self) == o,
            decreases ws@.len() - i,
        {
            let r = self.write1(&ws[i]);
            if let Err(e) = r {
                self.p.rollback();
                self.t = old_t;
                proof {
                    lemma_back(&o, self);
                }
                return Err(if matches!(e, DbError::Io) { DbError::Read } else { e });
            }
            proof {
                assert(all.take(i + 1).drop_last() =~= all.take(i as int));
                assert(all.take(i + 1).last() == write_view(ws@[i as int]));
            }
            i += 1;
        }
        proof {
            assert(all.take(i as int) =~= all);
        }
        self.finish(old_t, Ghost(o))
    }

    fn sync(&mut self) -> (r: Result<(), DbError>) {
        hide(trim);
        hide(map_of);
        let ghost o = *self;
        let r = self.p.sync();
        proof {
            o.lemma_view();
            lemma_lift_atomic(o.p.hist(), self.p.hist(), map_of(), o.p.safe(), trim(o.p.pgs()), o.s@, o.t@);
        }
        self.s = Ghost(o.t@);
        r
    }
}

} // verus!
