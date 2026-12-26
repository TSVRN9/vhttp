//! `TreeKv`: the ordered map on disk. One tree on the pager's pages, one page transaction per batch.
use crate::pager::*;
use crate::refused::*;
#[allow(unused_imports)]
use crate::redo::*;
#[allow(unused_imports)]
use crate::duo::Content;
#[cfg(verus_only)]
use crate::duo::{always, kind_found, kind_kept, lemma_found_kept};
use crate::store::*;
#[allow(unused_imports)]
use crate::vol::*;
use db_disk::either::Flushes;
use db_disk::disk::*;
#[allow(unused_imports)]
use db_disk::part::*;
#[allow(unused_imports)]
use dbspec::bytes::*;
#[allow(unused_imports)]
use dbspec::lift::*;
use dbspec::seams::*;
use dbtree::big::BigTree;
#[cfg(verus_only)]
use dbtree::big::{fits, heavy, holds, lemma_frame, lemma_unique, len_at};
use dbtree::btree::Error;
#[cfg(verus_only)]
use dbtree::btree::{inset, lg, upto};
#[cfg(verus_only)]
use dbtree::chain::pages_for;
#[allow(unused_imports)]
use dbtree::store::PageStore;
#[cfg(verus_only)]
use dbtree::check::yes;
#[cfg(verus_only)]
use dbtree::space::{mass, WORTH};
#[cfg(verus_only)]
use dbtree::tree::{same, step, Pages};
#[cfg(verus_only)]
use dbspec::serial::lookup;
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

/// `b` is the device `a` after some calls, none of which left it in a state from which opening could return more.
pub open spec fn harmless(a: DiskState, b: DiskState) -> bool {
    forall|k: int| a.trace.len() <= k < b.trace.len() ==> no_worse(a.media, #[trigger] b.trace[k])
}

proof fn lemma_harmless(a: DiskState, b: DiskState)
    requires
        unhurt(a, b),
    ensures
        harmless(a, b),
{
    assert forall|k: int| a.trace.len() <= k < b.trace.len() implies no_worse(a.media, #[trigger] b.trace[k]) by {
        let n = b.trace[k];
        assert(no_new(a.media, n));
        lemma_lift_possible(outcomes(n), map_of());
        assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(a.media).contains(r) by {
            let x = choose|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) && then(x, map_of()) == r;
            assert(after_crash(a.media, x));
            assert(outcomes(a.media).contains(x));
        }
    }
}

/// So the state it is in now, before the next call, is no worse either.
pub proof fn lemma_rest(a: DiskState, b: DiskState)
    requires
        a.media.wf(),
        steps(a, b, any()),
        harmless(a, b),
    ensures
        no_worse(a.media, b.media),
{
    if b.trace.len() > a.trace.len() {
        assert(b.media == b.trace[b.trace.len() - 1]);
    } else {
        lemma_cur_image(a.media);
        lemma_possible(a.media);
        lemma_lift_possible(outcomes(a.media), map_of());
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

// --- the room a batch takes ---

/// The most pages one write changes: the way down and back up, what is split and merged on it, and the pages of the old
/// value and the new one.
pub open spec fn work1(m: KvMap, w: Write) -> nat {
    5 * lg(m.len()) + 6 + pages_for(len_at(m, w.0)) + 2 * (if w.1 is Some { pages_for(w.1->0.len()) } else { 0 })
}

/// The same for the batch `ws` on `m`.
pub open spec fn work(m: KvMap, ws: Seq<Write>) -> nat
    decreases ws.len(),
{
    if ws.len() == 0 {
        0
    } else {
        work(m, ws.drop_last()) + work1(apply(m, ws.drop_last()), ws.last())
    }
}

pub proof fn lemma_work(m: KvMap, ws: Seq<Write>, i: int)
    requires
        0 <= i <= ws.len(),
    ensures
        work(m, ws.take(i)) <= work(m, ws),
    decreases ws.len(),
{
    if i < ws.len() {
        lemma_work(m, ws.drop_last(), i);
        assert(ws.drop_last().take(i) =~= ws.take(i));
    } else {
        assert(ws.take(i) =~= ws);
    }
}

/// Every key and value of `ws` is of a size the database takes.
pub open spec fn sizes_ok(ws: Seq<Write>) -> bool {
    forall|i: int| 0 <= i < ws.len() && (#[trigger] ws[i]).1 is Some ==> fits(ws[i].0, ws[i].1->0)
}

/// Why the store below the tree failed: `Full` exactly when no page is left, so nobody makes a file longer that has pages. (If the
/// device fails while no page is left, this says `Full` too; the longer file will show the rest.)
fn cause<D: Disk>(p: &Pager<D>, e: DbError) -> (r: DbError)
    requires
        p.wf(),
    ensures
        r is Full <==> p.full(),
        !(r is TooBig),
{
    if p.is_full() {
        return DbError::Full;
    }
    match e {
        DbError::Full | DbError::TooBig => DbError::Read(Place::Unsaid),
        e => e,
    }
}

// --- the map ---

/// What a database keeps from when it was made or opened: how often a commit flushes, and since when block 0 of the file says so (`TreeKv::since`).
pub ghost struct Made {
    pub flushes: Flushes,
    pub since: nat,
}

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

    /// Pages no one uses, and the blocks of the log.
    pub closed spec fn room(&self) -> Room {
        self.p.room()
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

    /// How often a commit flushes: what the file was created with.
    pub open spec fn flushes(&self) -> Flushes {
        self.room().flushes
    }

    /// The state of the trace from which on block 0 has said that, whenever a crash comes: when the file was made or opened, or before the opening if
    /// recovery was sure (`dbpager::duo::Duo::since`).
    pub open spec fn since(&self) -> nat {
        self.room().since
    }

    /// A crash now, or in any call since the file was made or opened, leaves a file with the same kind of log.
    pub proof fn lemma_kind(&self)
        requires
            self.wf(),
        ensures
            self.since() < self.dev().trace.len(),
            always(self.dev().trace, self.since() as int, self.flushes()),
    {
        self.p.lemma_kind();
    }

    pub fn flushes_exec(&self) -> (f: Flushes)
        ensures
            f == self.flushes(),
    {
        self.p.flushes_exec()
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

    /// Pages the file has for the map.
    pub closed spec fn total(&self) -> int {
        self.p.total()
    }

    /// No page is lost, and none is half empty for long: of the pages of the file, which are all but page 0, the log, twice, and the tables (`sized`), those that are not
    /// spare are at most one for each `WORTH` bytes of the entries `s` of the map, and one.
    pub proof fn lemma_space(&self, s: Seq<(Bytes, Bytes)>)
        requires
            self.wf(),
            !self.dead(),
            is_scan(s, self.view(), Seq::empty(), None),
        ensures
            WORTH * (self.total() - self.room().spare) <= mass(s) + WORTH,
            sized(self.dev(), self.log_blocks() as int, self.total() + 1),
    {
        self.p.lemma_total(self.t.foot@);
        self.t.lemma_space(self.p.live(), s);
    }

    pub proof fn lemma_hist(&self)
        ensures
            self.hist() == self.dev().trace.map_values(|m: Media| recovers_to(m)),
    {
        self.p.lemma_past();
        assert(self.hist() =~= self.dev().trace.map_values(|m: Media| recovers_to(m)));
    }

    /// One write of the batch; what it replaced.
    fn write1(&mut self, w: &WriteV) -> (r: Result<Option<Vec<u8>>, DbError>)
        requires
            old(self).p.wf(),
            old(self).seated(),
        ensures
            final(self).p.wf(),
            final(self).p.base() == old(self).p.base(),
            final(self).s == old(self).s,
            final(self).p.ghost_writes() <= old(self).p.ghost_writes() + work1(old(self).t@, write_view(*w)),
            r matches Ok(o) ==> was(o) == lookup(old(self).t@, w.0@) && final(self).seated() && final(self).t@ == apply1(
                old(self).t@,
                write_view(*w),
            ),
            r is Err ==> {
                ||| old(self).p.faulty()
                ||| final(self).p.full()
                ||| w.1 is Some && !fits(w.0@, w.1->0@)
            },
            r matches Err(e) ==> if e is Full {
                final(self).p.full()
            } else if e is TooBig {
                w.1 is Some && !fits(w.0@, w.1->0@)
            } else {
                old(self).p.faulty()
            },
    {
        let ghost o = *self;
        let r = match &w.1 {
            Some(v) => match self.t.put(&mut self.p, w.0.as_slice(), v) {
                Ok(o) => Ok(o),
                Err(Error::TooBig) => Err(DbError::TooBig),
                Err(Error::Store(e)) => Err(cause(&self.p, e)),
            },
            None => match self.t.delete(&mut self.p, w.0.as_slice()) {
                Ok(o) => Ok(o),
                Err(e) => Err(cause(&self.p, e)),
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
            o.lent() is None,
            old_t == o.t,
            old(self).p.wf(),
            old(self).seated(),
            old(self).p.base() == o.p.base(),
            old(self).s == o.s,
        ensures
            final(self).lent() is None,
            final(self).wf(),
            final(self).faulty() == o.faulty(),
            r is Err ==> o.faulty() || !takes(o.room().flushes, o.room().log, old(self).p.pending() + 1),
            r matches Err(DbError::Io) ==> o.faulty(),
            r matches Err(e) ==> e is Io || final(self).room() == (Room { writes: final(self).room().writes, ..o.room() }) && if e is TooBig {
                !takes(o.room().flushes, o.room().log, old(self).p.pending() + 1)
            } else {
                (e is Read || e is Corrupt) && o.faulty()
            },
            calls(o.dev(), final(self).dev()) <= o.room().append_calls(old(self).p.pending()),
            r matches Ok(flushed) ==> o.room().appended(final(self).room(), old(self).p.pending(), flushed),
            final(self).flushes() == o.flushes(),
            final(self).since() == o.since(),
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

    /// The writes of a batch, one after the other; what each replaced. After an `Err` some of them are made.
    fn write_all(&mut self, ws: &Vec<WriteV>) -> (r: Result<Vec<Option<Vec<u8>>>, DbError>)
        requires
            old(self).p.wf(),
            old(self).seated(),
        ensures
            final(self).p.wf(),
            final(self).p.base() == old(self).p.base(),
            final(self).s == old(self).s,
            final(self).p.ghost_writes() <= old(self).p.ghost_writes() + work(old(self).t@, writes_view(ws@)),
            r matches Ok(olds) ==> {
                &&& final(self).seated()
                &&& final(self).t@ == apply(old(self).t@, writes_view(ws@))
                &&& olds@.len() == ws@.len()
                &&& forall|j: int|
                    0 <= j < ws@.len() ==> was(#[trigger] olds@[j]) == lookup(
                        apply(old(self).t@, writes_view(ws@).take(j)),
                        writes_view(ws@)[j].0,
                    )
            },
            r matches Err(e) ==> if e is Full {
                final(self).p.full()
            } else if e is TooBig {
                !sizes_ok(writes_view(ws@))
            } else {
                old(self).p.faulty()
            },
    {
        let ghost (all, m0) = (writes_view(ws@), self.t@);
        assert(all.take(0) =~= Seq::empty());
        let mut i: usize = 0;
        let mut olds: Vec<Option<Vec<u8>>> = Vec::with_capacity(ws.len());
        while i < ws.len()
            invariant
                i <= ws@.len(),
                all == writes_view(ws@),
                m0 == old(self).t@,
                self.p.wf(),
                self.p.base() == old(self).p.base(),
                self.p.faulty() == old(self).p.faulty(),
                self.seated(),
                self.s == old(self).s,
                self.t@ == apply(m0, all.take(i as int)),
                olds@.len() == i,
                forall|j: int| 0 <= j < i ==> was(#[trigger] olds@[j]) == lookup(apply(m0, all.take(j)), all[j].0),
                self.p.ghost_writes() <= old(self).p.ghost_writes() + work(m0, all.take(i as int)),
            decreases ws@.len() - i,
        {
            let r = self.write1(&ws[i]);
            proof {
                assert(all.take(i + 1).drop_last() =~= all.take(i as int));
                assert(all.take(i + 1).last() == write_view(ws@[i as int]));
                lemma_work(m0, all, i + 1);
                assert(all[i as int] == write_view(ws@[i as int]));
            }
            match r {
                Ok(o) => olds.push(o),
                Err(e) => {
                    proof {
                        if e is TooBig {
                            assert(!sizes_ok(all));
                        }
                    }
                    return Err(e);
                },
            }
            i += 1;
        }
        assert(all.take(i as int) =~= all);
        Ok(olds)
    }

    /// Goes back to `o` from the middle of a batch.
    fn forget(&mut self, old_t: BigTree, Ghost(o): Ghost<Self>)
        requires
            o.wf(),
            !o.dead(),
            old_t == o.t,
            old(self).p.wf(),
            old(self).p.base() == o.p.base(),
            old(self).s == o.s,
        ensures
            final(self).lent() is None,
            final(self).back(&o),
    {
        self.p.rollback();
        self.t = old_t;
        proof {
            lemma_back(&o, self);
        }
    }

    /// Nothing happened since `o`.
    spec fn back(&self, o: &Self) -> bool {
        &&& self.wf()
        &&& !self.dead()
        &&& self.view() == o.view()
        &&& self.synced() == o.synced()
        &&& self.hist() == o.hist()
        &&& self.faulty() == o.faulty()
        &&& self.dev() == o.dev()
        &&& self.room() == (Room { writes: self.room().writes, ..o.room() })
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

    /// A new, empty database on `dev`, `log` blocks of which are the log, which flushes twice a commit. Nothing is promised about a crash before it returns.
    pub fn create(dev: D, log: u64, what: Content) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(k) ==> {
                &&& k.wf()
                &&& !k.dead()
                &&& k.lent() is None
                &&& k.view() == KvMap::empty()
                &&& k.synced() == k.view()
                &&& steps(dev@, k.dev(), any())
                &&& k.faulty() == dev@.faulty
                &&& k.log_blocks() == log - 1
                &&& k.flushes() is Two
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        Self::create_as(dev, log, what, Flushes::Two)
    }

    /// `create`, and every commit flushes as often as `f` says, for ever.
    pub fn create_as(dev: D, log: u64, what: Content, f: Flushes) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(k) ==> {
                &&& k.wf()
                &&& !k.dead()
                &&& k.lent() is None
                &&& k.view() == KvMap::empty()
                &&& k.synced() == k.view()
                &&& steps(dev@, k.dev(), any())
                &&& k.faulty() == dev@.faulty
                &&& k.log_blocks() == log - 1
                &&& k.flushes() == f
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        let ghost d0 = dev@;
        let mut p = Pager::create(dev, log, what, f)?;
        let ghost p0 = p;
        proof {
            p.lemma_pending();
        }
        let t = BigTree::create(&mut p);
        proof {
            p.lemma_pending();
        }
        let t = t?;
        let ghost p1 = p;
        p.set_root(t.t.root);
        let ghost p2 = p;
        proof {
            p.lemma_pending();
            lemma_takes_few(p.room().flushes, p.room().log, 3);
            lemma_takes(p.room().flushes, p.pending() + 1, 3);
        }
        p.commit()?;
        let ghost p3 = p;
        p.sync()?;
        proof {
            lemma_steps_trans(p2.dev(), p3.dev(), p.dev(), any());
            lemma_steps_trans(d0, p2.dev(), p.dev(), any());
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
        proof {
            p.lemma_log();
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
                &&& k.lent() is None
                &&& k.synced() == k.view()
                &&& k.faulty() == dev@.faulty
                &&& !k.faulty() || !s.contains(None) ==> s.contains(Some(k.view()))
                &&& steps(dev@, k.dev(), any())
                &&& calls(dev@, k.dev()) <= checked_calls(k.room().flushes, k.room().log as int, dev@.blocks() as int)
                &&& !s.contains(None) ==> harmless(dev@, k.dev())
                &&& kind_found(dev@, !s.contains(None), k.flushes(), k.since())
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& fair(e.why, dev@)
                &&& gave_up_checked(dev@, e.dev@)
                &&& !recovers_to(dev@.media).contains(None) ==> harmless(dev@, e.dev@) && kind_kept(dev@, e.dev@)
                &&& {
                    ||| dev@.faulty
                    ||| recovers_to(dev@.media).contains(None)
                    ||| dev@.blocks() > usize::MAX
                }
            },
    {
        hide(trim);
        hide(checked_calls);
        hide(gave_up_checked);
        hide(map_of);
        hide(steps);
        hide(harmless);
        hide(unhurt);
        hide(rec);
        hide(file_ok);
        let ghost d0 = dev@;
        let ghost m0 = dev@.media;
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
                        lemma_harmless(d0, e.dev@);
                    }
                }
                return Err(e);
            },
        };
        let ghost s = p.pgs();
        proof {
            if !recovers_to(m0).contains(None) {
                lemma_harmless(d0, p.dev());
            }
            p.lemma_clean();
            lemma_map_trim(s);
            if after_crash(m0, Some(trim(s))) {
                assert(outcomes(m0).contains(Some(trim(s))));
                assert(recovers_to(m0).contains(then(Some(trim(s)), map_of())));
            }
        }
        let t = match find_tree(&p, av) {
            Ok(Ok(t)) => t,
            Ok(Err(at)) => {
                proof {
                    Self::lemma_kept_kind(&p, d0);
                }
                return Err(NotOpened { why: Refused::Broken(at), dev: p.into_dev() });
            },
            Err(e) => {
                proof {
                    Self::lemma_kept_kind(&p, d0);
                }
                return Err(NotOpened { why: unread(e), dev: p.into_dev() });
            },
        };
        let k = TreeKv { p, t, s: Ghost(t@) };
        proof {
            k.lemma_opened(m0);
        }
        Ok(k)
    }

    /// `open` for a device that is known to hold a database after any crash, which the caller has proved: it reads the header, the log, the
    /// tables and page 0 and nothing else, and writes the log and the tables anew. `dbkv::db::theorem` and the lemmas after it give the precondition.
    pub fn open_known(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            !recovers_to(dev@.media).contains(None),
        ensures
            r matches Ok(k) ==> {
                &&& k.wf()
                &&& !k.dead()
                &&& k.lent() is None
                &&& k.synced() == k.view()
                &&& k.faulty() == dev@.faulty
                &&& recovers_to(dev@.media).contains(Some(k.view()))
                &&& steps(dev@, k.dev(), any())
                &&& calls(dev@, k.dev()) <= open_calls(k.room().flushes, k.room().log as int, dev@.blocks() as int)
                &&& harmless(dev@, k.dev())
                &&& kind_found(dev@, true, k.flushes(), k.since())
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& fair(e.why, dev@)
                &&& gave_up(dev@, e.dev@)
                &&& harmless(dev@, e.dev@)
                &&& kind_kept(dev@, e.dev@)
                &&& dev@.faulty || dev@.blocks() > usize::MAX
            },
    {
        hide(rec);
        hide(open_calls);
        hide(gave_up);
        hide(fair);
        hide(file_ok);
        hide(steps);
        hide(harmless);
        hide(unhurt);
        let ghost d0 = dev@;
        let ghost m0 = dev@.media;
        proof {
            lemma_all_formed(m0);
        }
        let p = match Pager::open(dev) {
            Ok(p) => p,
            Err(e) => {
                proof {
                    lemma_harmless(d0, e.dev@);
                }
                return Err(e);
            },
        };
        let ghost s = p.pgs();
        let ghost m = choose|m: KvMap| #[trigger] has_db(s, m);
        let ghost (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, m);
        proof {
            lemma_harmless(d0, p.dev());
            Self::lemma_whole_db(&p, m0, m, a, fl, foot);
        }
        let t = BigTree::open(p.root(), Ghost(p.live()), Ghost(m), Ghost(foot));
        let k = TreeKv { p, t, s: Ghost(t@) };
        proof {
            k.lemma_opened(m0);
        }
        Ok(k)
    }

    /// The kind of log stays through an opening that finds no tree.
    proof fn lemma_kept_kind(p: &Pager<D>, d0: DiskState)
        requires
            p.inv(),
            kind_found(d0, !recovers_to(d0.media).contains(None), p.room().flushes, p.room().since),
        ensures
            !recovers_to(d0.media).contains(None) ==> kind_kept(d0, p.dev()),
    {
        p.lemma_kind();
        if !recovers_to(d0.media).contains(None) {
            lemma_found_kept(d0, p.dev(), p.room().flushes, p.room().since);
        }
    }

    /// What a crash could leave is a database, so these pages are one, and this is where its map lies.
    proof fn lemma_whole_db(p: &Pager<D>, m0: Media, m: KvMap, a: Meta, fl: Seq<u64>, foot: Set<u64>)
        requires
            p.inv(),
            !p.dead(),
            p.lent() is None,
            p.clean(),
            after_crash(m0, Some(trim(p.pgs()))),
            !recovers_to(m0).contains(None),
            has_db(p.pgs(), m) || !exists|m: KvMap| #[trigger] has_db(p.pgs(), m),
            is_db(p.pgs(), a, fl, foot, m) || !has_db(p.pgs(), m),
        ensures
            is_db(p.pgs(), a, fl, foot, m),
            a == p.meta(),
            fl == p.free_list(),
            used_map(p.pgs(), a, fl) == p.live(),
    {
        hide(rec);
        hide(file_ok);
        hide(trim);
        let s = p.pgs();
        p.lemma_clean();
        lemma_map_trim(s);
        assert(outcomes(m0).contains(Some(trim(s))));
        if map_of()(s) is None {
            assert(then(Some(trim(s)), map_of()) == None::<KvMap>);
            assert(recovers_to(m0).contains(None));
        }
        assert(has_db(s, m));
        lemma_meta_inj(a, p.meta());
        lemma_free_unique(s, a, fl, p.free_list());
    }

    /// What a freshly opened map says of the device it came from.
    proof fn lemma_opened(&self, m0: Media)
        requires
            self.p.inv(),
            !self.p.dead(),
            self.p.clean(),
            self.seated(),
        ensures
            map_of()(trim(self.p.pgs())) == Some(self.t@),
            after_crash(m0, Some(trim(self.p.pgs()))) ==> recovers_to(m0).contains(Some(self.t@)),
    {
        let s = trim(self.p.pgs());
        self.lemma_view();
        assert(then(Some(s), map_of()) == Some(self.t@));
        if after_crash(m0, Some(s)) {
            assert(outcomes(m0).contains(Some(s)));
        }
    }

    /// `Kv::get`, and how many pages it read: a descent, and the pages of a long value.
    pub fn get_counted(&self, k: &[u8]) -> (r: (Result<Option<Vec<u8>>, DbError>, Ghost<nat>))
        requires
            self.wf(),
            !self.dead(),
        ensures
            r.0 matches Ok(None) ==> !self.view().contains_key(k@),
            r.0 matches Ok(Some(v)) ==> self.view().contains_pair(k@, v@),
            r.0 is Err ==> self.faulty() || self.lent() is Some,
            r.1@ <= lg(self.view().len()) + 1 + pages_for(len_at(self.view(), k@)),
    {
        let mut s = Reader::new(&self.p);
        let r = self.t.get(&mut s, k);
        (r, Ghost(s.reads()))
    }

    /// `Kv::scan`, and how many pages it read: a descent for each batch, each batch but the last gives an entry, and the
    /// pages of the long values returned.
    pub fn scan_counted(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: (Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>, Ghost<nat>))
        requires
            self.wf(),
            !self.dead(),
        ensures
            r.0 matches Ok(s) ==> {
                &&& is_scan(pairs_view(s@), self.view(), lo@, opt_view(hi))
                &&& r.1@ <= descents(self.view().len(), s@.len() + 1) + heavy(pairs_view(s@))
            },
            r.0 is Err ==> self.faulty() || self.lent() is Some,
    {
        let mut s = Reader::new(&self.p);
        let ghost n = self.t@.len();
        let b = match self.t.scan(&mut s, lo, hi) {
            Ok(b) => b,
            Err(e) => return (Err(e), Ghost(s.reads())),
        };
        let mut all = b.entries;
        let mut next = b.next;
        proof {
            lemma_scan_len(pairs_view(all@), self.t@, lo@, upto(next, opt_view(hi)));
            lemma_descents(n, 1, all@.len() + if next is Some { 0nat } else { 1 });
        }
        while let Some(from) = next
            invariant
                s.wf(),
                s.pages() == self.p.live(),
                s.base() == (self.p.faulty() || self.p.lent() is Some),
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
                Err(e) => return (Err(e), Ghost(s.reads())),
            };
            let ghost (x, y, e) = (pairs_view(all@), pairs_view(b.entries@), upto(b.next, opt_view(hi)));
            all.append(&mut b.entries);
            next = b.next;
            proof {
                assert(pairs_view(all@) =~= x + y);
                lemma_heavy_add(x, y);
                lemma_scan_join(x, y, self.t@, lo@, from@, e);
                lemma_scan_len(pairs_view(all@), self.t@, lo@, e);
                lemma_descents(n, l0 + 1, all@.len() + if next is Some { 0nat } else { 1 });
                if next is Some {
                    lemma_lex_trans(lo@, from@, next->0@);
                }
            }
        }
        (Ok(all), Ghost(s.reads()))
    }
}

proof fn lemma_heavy_add(x: Seq<(Bytes, Bytes)>, y: Seq<(Bytes, Bytes)>)
    ensures
        heavy(x + y) == heavy(x) + heavy(y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        assert((x + y).drop_last() =~= x + y.drop_last());
        lemma_heavy_add(x, y.drop_last());
    }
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

/// The tree in the pages in use, `av`, if it is a whole one and has all of them. `Ok(Err(p))`: the pages are no database, as was seen at page `p`.
fn find_tree<D: Disk>(p: &Pager<D>, av: Vec<bool>) -> (r: Result<Result<BigTree, u64>, DbError>)
    requires
        p.inv(),
        !p.dead(),
        p.lent() is None,
        p.clean(),
        av@.len() <= p.pgs().len(),
        forall|x: u64| #[trigger] yes(av@, x) <==> used(p.meta(), p.free_list(), x),
    ensures
        r matches Ok(Ok(t)) ==> {
            &&& t.root() == p.meta().root
            &&& t.inv(p.live())
            &&& forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x)
        },
        r matches Ok(Err(_)) ==> map_of()(p.pgs()) is None,
        r is Err ==> p.faulty(),
{
    let mut av = av;
    let ghost a = av@;
    let root = p.root();
    proof {
        p.lemma_clean();
        lemma_used_map(p.now(), p.meta(), p.free_list());
        assert forall|x: u64| #[trigger] yes(a, x) implies p.live().contains_key(x) by {
            assert(used(p.meta(), p.free_list(), x));
        }
    }
    let ghost some = map_of()(p.pgs()) is Some;
    let ghost mut m = KvMap::empty();
    let ghost mut foot = Set::<u64>::empty();
    proof {
        let x = lemma_the_tree(p);
        m = x.0;
        foot = x.1;
    }
    proof {
        if some {
            assert forall|x: u64| #[trigger] foot.contains(x) <==> yes(a, x) by {
                assert(used(p.meta(), p.free_list(), x) <==> yes(a, x));
            }
        }
    }
    let found = {
        let mut rd = Reader::new(p);
        match dbtree::big::check(&mut rd, root, &mut av)? {
            Some(t) => Ok(t),
            None => Err(rd.last()),
        }
    };
    let t = match found {
        Ok(t) => t,
        Err(at) => return Ok(Err(at)),
    };
    proof {
        if some {
            lemma_unique(p.live(), root, m, foot, t@, t.foot@);
            assert forall|x: u64| !yes(av@, x) by {
                assert(inset(t.foot@)(x) <==> foot.contains(x));
            }
        }
    }
    // a page that is neither free nor in the tree
    if let Some(at) = dbtree::check::first(&av) {
        return Ok(Err(at));
    }
    proof {
        assert forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> t.foot@.contains(x) by {
            assert(yes(a, x) <==> used(p.meta(), p.free_list(), x));
            assert(!yes(av@, x));
            assert(inset(t.foot@)(x) <==> t.foot@.contains(x));
        }
    }
    Ok(Ok(t))
}

/// The map and the pages of its tree, if the pages are a database.
proof fn lemma_the_tree<D: Disk>(p: &Pager<D>) -> (r: (KvMap, Set<u64>))
    requires
        p.inv(),
        !p.dead(),
        p.lent() is None,
        p.clean(),
    ensures
        map_of()(p.pgs()) is Some ==> {
            &&& holds(p.live(), p.meta().root, r.0, r.1)
            &&& forall|x: u64| #[trigger] used(p.meta(), p.free_list(), x) <==> r.1.contains(x)
        },
{
    let s = p.pgs();
    let m = choose|m: KvMap| #[trigger] has_db(s, m);
    let (b, fl, foot) = choose|b: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, b, fl, foot, m);
    p.lemma_clean();
    if map_of()(s) is Some {
        assert(has_db(s, m));
        lemma_meta_inj(b, p.meta());
        lemma_free_unique(s, b, fl, p.free_list());
    }
    (m, foot)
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

    closed spec fn faulty(&self) -> bool {
        self.p.faulty()
    }

    type Made = Made;

    open spec fn made(&self) -> Made {
        Made { flushes: self.flushes(), since: self.since() }
    }

    type Loan = Loan<D>;

    closed spec fn lent(&self) -> Option<Loan<D>> {
        self.p.lent()
    }

    open spec fn ready(l: Loan<D>) -> bool {
        l.inv()
    }

    open spec fn flushed(a: Loan<D>, b: Loan<D>, ok: bool) -> bool {
        a.flushed(&b, ok)
    }

    closed spec fn scrubbed(&self, from: u64, s: Scrub) -> bool {
        self.p.scrubbed(from, s)
    }

    fn check(&self, from: u64, n: u64) -> (r: Scrub) {
        self.p.check(from, n)
    }

    fn keep(&self, pages: usize) {
        self.p.keep(pages)
    }

    fn is_lent(&self) -> (r: bool) {
        self.p.is_lent()
    }

    fn lend(&mut self) -> (r: Option<Loan<D>>)
        ensures
            final(self).dev() == old(self).dev(),
            final(self).room() == old(self).room(),
    {
        hide(trim);
        hide(map_of);
        let ghost o = *self;
        let r = self.p.lend();
        proof {
            o.lemma_view();
        }
        r
    }

    fn flush(l: &mut Loan<D>) -> (r: Result<(), DbError>) {
        l.flush()
    }

    fn land(&mut self, l: Loan<D>, r: Result<(), DbError>, from: Ghost<Loan<D>>)
        ensures
            calls(old(self).dev(), final(self).dev()) <= old(self).room().flush_calls(from@.tidies()),
            r is Ok ==> old(self).room().landed(final(self).room(), from@.tidies()),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
    {
        hide(trim);
        hide(map_of);
        let ghost o = *self;
        proof {
            self.p.lemma_lent();
        }
        self.p.land(l, r, from);
        proof {
            o.lemma_view();
            lemma_lift_atomic(o.p.hist(), self.p.hist(), map_of(), o.p.safe(), trim(o.p.pgs()), o.s@, o.t@);
        }
        self.s = Ghost(o.t@);
    }

    /// Keys and values are not too long, and there are pages and log enough for the most the batch can change.
    open spec fn fits(&self, ws: Seq<Write>) -> bool {
        sizes_ok(ws) && self.room().takes(work(self.view(), ws))
    }

    open spec fn spare(&self) -> int {
        self.room().spare
    }

    open spec fn needs(m: KvMap, ws: Seq<Write>) -> nat {
        work(m, ws)
    }

    proof fn lemma_wf(&self) {
        self.p.lemma_durable();
        lemma_lift_durable(self.p.hist(), map_of(), self.p.safe(), self.s@);
    }

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>)
        ensures
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        self.get_counted(k).0
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>)
        ensures
            r is Err ==> self.faulty() || self.lent() is Some,
    {
        self.scan_counted(lo, hi).0
    }

    open spec fn deep(&self) -> nat {
        2 * lg(self.view().len()) + 2
    }

    /// A leaf of the tree begins at `k`.
    closed spec fn edge(&self, k: Bytes) -> bool {
        self.t.edge(self.p.live(), k)
    }

    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Outline, DbError>) {
        let mut s = Reader::new(&self.p);
        let (rows, next) = self.t.outline(&mut s, from, to, most)?;
        Ok(Outline { rows, next, pages: Ghost(s.reads()) })
    }

    fn append(&mut self, ws: &Vec<WriteV>) -> (r: Result<Appended, DbError>)
        ensures
            calls(old(self).dev(), final(self).dev()) <= old(self).room().append_calls(work(old(self).view(), writes_view(ws@))),
            r matches Ok(a) ==> old(self).room().appended(final(self).room(), work(old(self).view(), writes_view(ws@)), a.flushed),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
    {
        let ghost o = *self;
        let ghost (all, m0) = (writes_view(ws@), self.t@);
        let old_t = self.t.save();
        proof {
            self.p.lemma_pending();
            self.p.lemma_clean();
            assert(old_t == o.t);
        }
        let olds = match self.write_all(ws) {
            Ok(olds) => olds,
            Err(e) => {
                proof {
                    self.p.lemma_pending();
                }
                self.forget(old_t, Ghost(o));
                return Err(if matches!(e, DbError::Io) { DbError::Read(Place::Unsaid) } else { e });
            },
        };
        proof {
            self.p.lemma_pending();
            let r = o.room();
            lemma_takes(r.flushes, self.p.pending() + 1, work(m0, all) + 1);
            lemma_append_calls(r.flushes, self.p.pending() + 1, work(m0, all) + 1, r.queue, r.free, r.log);
            lemma_append_calls(r.flushes, self.p.pending() + 1, work(m0, all) + 1, 0, r.free, r.log);
        }
        let flushed = self.finish(old_t, Ghost(o))?;
        Ok(Appended { flushed, olds })
    }

    fn sync(&mut self) -> (r: Result<(), DbError>)
        ensures
            calls(old(self).dev(), final(self).dev()) <= old(self).room().sync_calls(),
            r is Ok ==> old(self).room().synced(final(self).room()),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
    {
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
