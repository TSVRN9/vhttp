//! `TreeKv`: the ordered map on disk. One tree on the pager's pages, one page transaction per batch.
#[allow(unused_imports)]
use crate::duo::*;
use crate::pager::*;
#[allow(unused_imports)]
use crate::redo::Pgs;
#[allow(unused_imports)]
use crate::vol::*;
use db_disk::disk::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::lift::*;
use dbspec::seams::*;
use dbtree::btree::{BTree, Error};
#[cfg(verus_only)]
use dbtree::btree::{holds, inset, lemma_frame, lemma_unique, upto};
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

/// The maps recovery may return after a crash at `m`; `None`: it may find no database.
pub open spec fn recovers_to(m: Moment) -> ISet<Option<KvMap>> {
    lift_set(outcomes(m), map_of())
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
pub proof fn lemma_restart(m: Moment, n: Moment)
    requires
        m.log.crashes_to(n.log),
        m.file.crashes_to(n.file),
    ensures
        forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) ==> recovers_to(m).contains(r),
{
    assert forall|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) implies outcomes(m).contains(x) by {
        let (l, f) = choose|l: Image, f: Image| #[trigger] n.log.crash_image(l) && #[trigger] n.file.crash_image(f) && rec(l, f, x);
        lemma_crash_again(m.log, n.log, l);
        lemma_crash_again(m.file, n.file, f);
    }
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m).contains(r) by {
        let x = choose|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) && then(x, map_of()) == r;
        assert(outcomes(m).contains(x));
    }
}

// --- the map ---

pub struct TreeKv<L: Disk, P: Disk> {
    p: Pager<L, P>,
    t: BTree,
}

impl<L: Disk, P: Disk> TreeKv<L, P> {
    /// The tree is in the pages in use, and is all of them.
    spec fn seated(&self) -> bool {
        &&& self.t.root == self.p.meta().root
        &&& self.t.inv(self.p.live())
        &&& forall|x: u64| #[trigger] used(self.p.meta(), self.p.free_list(), x) <==> self.t.foot@.contains(x)
    }

    /// The past of the two devices, moment by moment.
    pub closed spec fn past(&self) -> Seq<Moment> {
        self.p.past()
    }

    /// What the two devices are now.
    pub closed spec fn devices(&self) -> Moment {
        self.p.devices()
    }

    /// The devices may fail. A read that fails means they did.
    pub closed spec fn faulty(&self) -> bool {
        self.p.faulty()
    }

    pub proof fn lemma_devices(&self)
        requires
            self.wf(),
            !self.dead(),
        ensures
            self.past().len() > 0,
            self.past().last() == self.devices(),
    {
        self.p.lemma_devices();
    }

    pub proof fn lemma_hist(&self)
        ensures
            self.hist() == self.past().map_values(|m: Moment| recovers_to(m)),
    {
        self.p.lemma_past();
        assert(self.hist() =~= self.past().map_values(|m: Moment| recovers_to(m)));
    }

    /// One write of the batch.
    fn write1(&mut self, w: &WriteV) -> (r: Result<(), DbError>)
        requires
            old(self).p.wf(),
            old(self).seated(),
        ensures
            final(self).p.wf(),
            final(self).p.base() == old(self).p.base(),
            r is Ok ==> final(self).seated() && final(self).t@ == apply1(old(self).t@, write_view(*w)),
    {
        let ghost o = *self;
        let r = match &w.1 {
            Some(v) => match self.t.put(&mut self.p, w.0.as_slice(), copy(v)) {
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
    fn finish(&mut self, old_t: BTree, Ghost(o): Ghost<Self>) -> (r: Result<(), DbError>)
        requires
            o.wf(),
            !o.dead(),
            old_t == o.t,
            old(self).p.wf(),
            old(self).seated(),
            old(self).p.base() == o.p.base(),
        ensures
            final(self).wf(),
            atomic(o.hist(), final(self).hist(), o.t@, old(self).t@),
            r is Ok ==> !final(self).dead() && final(self).t@ == old(self).t@,
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| !(e is Io) && !final(self).dead() && final(self).t@ == o.t@ && final(self).hist() == o.hist()
            },
    {
        let ghost before = *self;
        proof {
            o.lemma_view();
            self.p.lemma_target();
            assert(is_db(self.p.target(), self.p.meta(), self.p.free_list(), self.t.foot@, self.t@));
            lemma_map_of(self.p.target(), self.t@);
        }
        let r = self.p.commit();
        proof {
            lemma_lift_atomic(o.p.hist(), self.p.hist(), map_of(), o.p.pgs(), before.p.target(), o.t@, before.t@);
        }
        match r {
            Ok(_) => {
                proof {
                    let (p1, p) = (before.p, self.p);
                    lemma_used_map(p1.now(), p1.meta(), p1.free_list());
                    lemma_used_map(p.now(), p.meta(), p.free_list());
                    assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> self.t.foot@.contains(x) by {
                        assert(p.live().contains_key(x) <==> used(p.meta(), p.free_list(), x));
                        assert(p1.live().contains_key(x) <==> used(p1.meta(), p1.free_list(), x));
                    }
                }
                Ok(())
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
    {
        self.p.lemma_clean();
        assert(is_db(self.p.pgs(), self.p.meta(), self.p.free_list(), self.t.foot@, self.t@));
        lemma_map_of(self.p.pgs(), self.t@);
    }

    /// A new, empty database. Nothing is promised about a crash before it returns.
    pub fn create(log: L, file: P) -> (r: Result<Self, DbError>)
        requires
            log@.ready(),
            file@.ready(),
        ensures
            r matches Ok(k) ==> k.wf() && !k.dead() && k.view() == KvMap::empty(),
    {
        let mut p = Pager::create(log, file)?;
        let ghost p0 = p;
        let t = BTree::create(&mut p)?;
        let ghost p1 = p;
        p.set_root(t.root);
        let ghost p2 = p;
        p.commit()?;
        proof {
            let none = Set::<u64>::empty();
            lemma_used_map(p0.now(), p0.meta(), p0.free_list());
            assert(step(p0.live(), p1.live(), inset(none), inset(t.foot@)));
            lemma_seats(p0, p1, none, t.foot@);
            lemma_used_map(p1.now(), p1.meta(), p1.free_list());
            lemma_used_map(p.now(), p.meta(), p.free_list());
            assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x) by {
                assert(p.live().contains_key(x) <==> used(p.meta(), p.free_list(), x));
                assert(p1.live().contains_key(x) <==> used(p1.meta(), p1.free_list(), x));
            }
        }
        Ok(TreeKv { p, t })
    }

    /// Opens whatever the two devices hold. A call that returns `Ok` found a whole database: page 0, the free list, every node
    /// of the tree, and no page unaccounted for. If every outcome of a crash at these devices is a database, one of them
    /// is returned and no crash meanwhile adds another. If not, the devices hold bytes this code did not leave, and the
    /// map returned is what a crash there could give (`faulty` devices, which may answer a read with different bytes
    /// each time, aside); what was taken from the page file has been written back, so it stays that.
    /// Reads every page in use, and writes it if it is in the page file; `open_known` does not.
    pub fn open(log: L, file: P) -> (r: Result<Self, DbError>)
        requires
            log@.ready(),
            file@.ready(),
        ensures
            r matches Ok(k) ==> {
                let s = recovers_to(Moment { log: log@.media, file: file@.media });
                &&& k.wf()
                &&& !k.dead()
                &&& k.faulty() == (log@.faulty || file@.faulty)
                &&& !k.faulty() || !s.contains(None) ==> s.contains(Some(k.view()))
                &&& !s.contains(None) ==> forall|i: int, x: Option<KvMap>|
                    0 <= i < k.hist().len() && #[trigger] k.hist()[i].contains(x) ==> s.contains(x)
            },
            r is Err ==> {
                ||| log@.faulty
                ||| file@.faulty
                ||| recovers_to(Moment { log: log@.media, file: file@.media }).contains(None)
                ||| log@.blocks() < 3
                ||| file@.blocks() > usize::MAX
            },
    {
        let ghost m0 = Moment { log: log@.media, file: file@.media };
        proof {
            if !recovers_to(m0).contains(None) {
                lemma_all_formed(m0);
            }
        }
        let (p, av) = Pager::open_checked(log, file)?;
        let mut av = av;
        let ghost s = p.pgs();
        let ghost a = av@;
        proof {
            p.lemma_clean();
            lemma_used_map(p.now(), p.meta(), p.free_list());
            assert forall|x: u64| #[trigger] yes(a, x) implies p.live().contains_key(x) by {
                assert(used(p.meta(), p.free_list(), x));
            }
            if after_crash(m0, Some(s)) {
                assert(outcomes(m0).contains(Some(s)));
                assert(recovers_to(m0).contains(then(Some(s), map_of())));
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
        let found = {
            let mut rd = Reader::new(&p);
            dbtree::check::tree(&mut rd, root, &mut av)?
        };
        let t = match found {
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
        let k = TreeKv { p, t };
        proof {
            assert forall|x: u64| #[trigger] used(k.p.meta(), k.p.free_list(), x) <==> k.t.foot@.contains(x) by {
                assert(yes(a, x) <==> used(k.p.meta(), k.p.free_list(), x));
                assert(!yes(av@, x));
                assert(inset(t.foot@)(x) <==> t.foot@.contains(x));
            }
            k.lemma_opened(m0);
        }
        Ok(k)
    }

    /// `open` for devices that are known to hold a database after any crash, which the caller has proved: it reads the log and
    /// page 0 and nothing else. `dbkv::db::theorem` and the lemmas after it give the precondition.
    pub fn open_known(log: L, file: P) -> (r: Result<Self, DbError>)
        requires
            log@.ready(),
            file@.ready(),
            !recovers_to(Moment { log: log@.media, file: file@.media }).contains(None),
        ensures
            r matches Ok(k) ==> {
                let s = recovers_to(Moment { log: log@.media, file: file@.media });
                &&& k.wf()
                &&& !k.dead()
                &&& s.contains(Some(k.view()))
                &&& forall|i: int, x: Option<KvMap>| 0 <= i < k.hist().len() && #[trigger] k.hist()[i].contains(x) ==> s.contains(x)
            },
    {
        let ghost m0 = Moment { log: log@.media, file: file@.media };
        proof {
            lemma_all_formed(m0);
        }
        let p = Pager::open(log, file)?;
        let ghost s = p.pgs();
        let ghost m = choose|m: KvMap| #[trigger] has_db(s, m);
        let ghost (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m);
        proof {
            assert(outcomes(m0).contains(Some(s)));
            if map_of()(s) is None {
                assert(then(Some(s), map_of()) == None::<KvMap>);
                assert(recovers_to(m0).contains(None));
            }
            assert(has_db(s, m));
            p.lemma_clean();
            lemma_meta_inj(a, p.meta());
            lemma_free_unique(s, a, fl, p.free_list());
        }
        let t = BTree::open(p.root(), Ghost(p.live()), Ghost(m), Ghost(foot));
        let k = TreeKv { p, t };
        proof {
            k.lemma_opened(m0);
        }
        Ok(k)
    }

    /// What a freshly opened map says of the devices it came from.
    proof fn lemma_opened(&self, m0: Moment)
        requires
            self.p.inv(),
            !self.p.dead(),
            self.p.clean(),
            self.seated(),
        ensures
            after_crash(m0, Some(self.p.pgs())) ==> recovers_to(m0).contains(Some(self.t@)),
            (forall|k: int, x: Option<Pgs>| 0 <= k < self.p.hist().len() && #[trigger] self.p.hist()[k].contains(x) ==> after_crash(m0, x))
                ==> forall|i: int, x: Option<KvMap>|
                0 <= i < self.hist().len() && #[trigger] self.hist()[i].contains(x) ==> recovers_to(m0).contains(x),
    {
        let s = self.p.pgs();
        self.lemma_view();
        assert(then(Some(s), map_of()) == Some(self.t@));
        if after_crash(m0, Some(s)) {
            assert(outcomes(m0).contains(Some(s)));
        }
        if forall|k: int, x: Option<Pgs>| 0 <= k < self.p.hist().len() && #[trigger] self.p.hist()[k].contains(x) ==> after_crash(m0, x) {
            assert forall|i: int, x: Option<KvMap>| 0 <= i < self.hist().len() && #[trigger] self.hist()[i].contains(x) implies recovers_to(
                m0,
            ).contains(x) by {
                let y = choose|y: Option<Pgs>| #[trigger] self.p.hist()[i].contains(y) && then(y, map_of()) == x;
                assert(after_crash(m0, y));
                assert(outcomes(m0).contains(y));
            }
        }
    }
}

proof fn lemma_all_formed(m0: Moment)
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
proof fn lemma_seats<L: Disk, P: Disk>(p0: Pager<L, P>, p1: Pager<L, P>, a: Set<u64>, b: Set<u64>)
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
proof fn lemma_back<L: Disk, P: Disk>(o: &TreeKv<L, P>, n: &TreeKv<L, P>)
    requires
        o.wf(),
        !o.dead(),
        n.p.inv(),
        !n.p.dead(),
        n.p.clean(),
        n.p.pgs() == o.p.pgs(),
        n.p.hist() == o.p.hist(),
        n.t == o.t,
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

/// Entries as many as they are keys.
proof fn lemma_scan_len(s: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, m, lo, hi),
    ensures
        s.len() <= m.len(),
{
    let ks = s.map_values(|e: (Bytes, Bytes)| e.0);
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i] != ks[j] by {
        lemma_lex_irrefl(ks[i]);
        if i < j {
            assert(lex_lt(s[i].0, s[j].0));
        } else {
            assert(lex_lt(s[j].0, s[i].0));
        }
    }
    ks.unique_seq_to_set();
    assert forall|k: Bytes| #[trigger] ks.to_set().contains(k) implies m.dom().contains(k) by {
        let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
        assert(m.contains_pair(s[i].0, s[i].1));
    }
    vstd::set_lib::lemma_len_subset(ks.to_set(), m.dom());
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

/// The first entry of a batch is the first there is.
proof fn lemma_first(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes, hi: Option<Bytes>)
    requires
        is_scan(s, m, from, hi),
        s.len() == 0 ==> hi is None,
    ensures
        is_seek(if s.len() > 0 { Some(s[0]) } else { None }, m, from),
{
    assert forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(from, j) implies s.len() > 0 && lex_le(s[0].0, j) by {
        if in_range(j, from, hi) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == j;
            if i > 0 {
                assert(lex_lt(s[0].0, s[i].0));
            }
        } else {
            let h = hi->0;
            assert(in_range(s[0].0, from, hi));
            lemma_lex_total(j, h);
            if j != h {
                lemma_lex_trans(s[0].0, h, j);
            }
        }
    }
}

impl<L: Disk, P: Disk> Kv for TreeKv<L, P> {
    closed spec fn wf(&self) -> bool {
        &&& self.p.inv()
        &&& !self.p.dead() ==> self.p.clean() && self.seated()
    }

    closed spec fn view(&self) -> KvMap {
        self.t@
    }

    closed spec fn hist(&self) -> History<KvMap> {
        lift(self.p.hist(), map_of())
    }

    closed spec fn dead(&self) -> bool {
        self.p.dead()
    }

    proof fn lemma_wf(&self) {
        self.p.lemma_durable();
        self.lemma_view();
        lemma_lift_durable(self.p.hist(), map_of(), self.p.pgs(), self.t@);
    }

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        let mut s = Reader::new(&self.p);
        self.t.get(&mut s, k)
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        let mut s = Reader::new(&self.p);
        let b = self.t.scan(&mut s, lo, hi)?;
        let mut all = b.entries;
        let mut next = b.next;
        proof {
            lemma_scan_len(pairs_view(all@), self.t@, lo@, upto(next, opt_view(hi)));
        }
        while let Some(from) = next
            invariant
                s.wf(),
                s.pages() == self.p.live(),
                s.base() == self.p.faulty(),
                self.t.inv(self.p.live()),
                is_scan(pairs_view(all@), self.t@, lo@, upto(next, opt_view(hi))),
                all@.len() <= self.t@.len(),
                next matches Some(n) ==> lex_lt(lo@, n@) && (opt_view(hi) matches Some(t) ==> lex_lt(n@, t)),
            ensures
                is_scan(pairs_view(all@), self.t@, lo@, opt_view(hi)),
            decreases self.t@.len() - all@.len() + if next is Some { 1int } else { 0 },
        {
            let mut b = self.t.scan(&mut s, from.as_slice(), hi)?;
            let ghost (x, y, e) = (pairs_view(all@), pairs_view(b.entries@), upto(b.next, opt_view(hi)));
            all.append(&mut b.entries);
            next = b.next;
            proof {
                assert(pairs_view(all@) =~= x + y);
                lemma_scan_join(x, y, self.t@, lo@, from@, e);
                lemma_scan_len(pairs_view(all@), self.t@, lo@, e);
                if next is Some {
                    lemma_lex_trans(lo@, from@, next->0@);
                }
            }
        }
        Ok(all)
    }

    fn seek(&self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>)
        ensures
            r is Err ==> self.faulty(),
    {
        let mut s = Reader::new(&self.p);
        let mut b = self.t.scan(&mut s, from, None)?;
        proof {
            lemma_first(pairs_view(b.entries@), self.t@, from@, upto(b.next, None));
        }
        if b.entries.len() == 0 {
            Ok(None)
        } else {
            Ok(Some(b.entries.remove(0)))
        }
    }

    fn apply(&mut self, ws: &Vec<WriteV>) -> (r: Result<(), DbError>) {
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
}

} // verus!
