//! The volume: a fixed number of pages, updated many at a time, atomically also across a crash. A batch is one log record;
//! the page file is written only from the log (`checkpoint`), when the log is full.
use crate::duo::*;
use crate::cache::*;
use crate::redo::*;
use crate::table::*;
use db_disk::crc::read_le32;
use db_disk::disk::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::log::{chunks_len, lemma_chunks_more};
use db_disk::log::DATA;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
#[cfg(verus_only)]
use dbspec::lift::lemma_atomic_trans;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

// --- recovery ---

/// Recovery of `img` may yield `r`, the pages that count; `None`: it is not a database file.
pub open spec fn rec(img: Image, r: Option<Pgs>) -> bool {
    match r {
        None => !exists|n: u64| #[trigger] laid(img, n) && wal_good(log_of(n, img)),
        Some(s) => exists|n: u64, rs: Records| #[trigger]
            laid(img, n) && #[trigger] recovers(log_of(n, img), rs) && s == trim(redo(pages_of(file_of(n, img)), rs)),
    }
}

/// If no crash outcome is a file that cannot be read, recovery is sure to succeed.
pub proof fn lemma_readable(m: Media)
    requires
        !after_crash(m, None),
    ensures
        duo_sure(m),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies readable(img) by {
        assert(!rec(img, None));
    }
}

/// After a crash at `m` recovery may yield `r`.
pub open spec fn after_crash(m: Media, r: Option<Pgs>) -> bool {
    exists|img: Image| #[trigger] m.crash_image(img) && rec(img, r)
}

pub open spec fn outcomes(m: Media) -> ISet<Option<Pgs>> {
    ISet::new(|r: Option<Pgs>| after_crash(m, r))
}

/// What a crash leads to from each state of a device.
pub open spec fn hist_of(trace: Seq<Media>) -> History<Pgs> {
    trace.map_values(|m: Media| outcomes(m))
}

/// A crash at any moment has an outcome.
pub proof fn lemma_possible(m: Media)
    requires
        m.some_image(),
    ensures
        possible(outcomes(m)),
{
    let img = choose|img: Image| #[trigger] m.crash_image(img);
    if exists|n: u64| #[trigger] laid(img, n) && wal_good(log_of(n, img)) {
        let n = choose|n: u64| #[trigger] laid(img, n) && wal_good(log_of(n, img));
        let rs = lemma_good_recovers(log_of(n, img));
        let s = trim(redo(pages_of(file_of(n, img)), rs));
        assert(rec(img, Some(s)));
        assert(outcomes(m).contains(Some(s)));
    } else {
        assert(rec(img, None));
        assert(outcomes(m).contains(None));
    }
}

/// What a crash at `m` leads to, one at `m0` could; and it leads somewhere.
pub open spec fn no_new(m0: Media, m: Media) -> bool {
    possible(outcomes(m)) && forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> after_crash(m0, r)
}

/// `b` is the device `a` after some calls, and in every state it entered meanwhile a crash leads nowhere one at `a` could not.
pub open spec fn unhurt(a: DiskState, b: DiskState) -> bool {
    forall|k: int| a.trace.len() <= k < b.trace.len() ==> no_new(a.media, #[trigger] b.trace[k])
}

/// `open` failed; the device comes back, with every state it was in.
pub struct NotOpened<D> {
    pub why: DbError,
    pub dev: D,
}

/// The last thing `ws` writes to page `b`.
pub open spec fn last_write(ws: Seq<(u64, Vec<u8>)>, b: int) -> Option<Seq<u8>>
    decreases ws.len(),
{
    if ws.len() == 0 {
        None
    } else if ws.last().0 == b {
        Some(ws.last().1@)
    } else {
        last_write(ws.drop_last(), b)
    }
}

/// `ws` written in order.
pub open spec fn put_all(s: Pgs, ws: Seq<(u64, Vec<u8>)>) -> Pgs {
    Seq::new(s.len(), |b: int| or(last_write(ws, b), s[b]))
}

/// A page the log says nothing about is settled in the file, or holds nothing.
pub open spec fn covers(v: PagesView, rs: Records) -> bool {
    &&& v.settled.len() == v.pages.len()
    &&& forall|b: int| 0 <= b < v.pages.len() && #[trigger] top(rs, b) is None && v.pages[b] is Some ==> v.settled[b]
}

/// Pages the log does not cover are settled if they count, so any image of the file will do.
proof fn lemma_file_gives(f: Image, v: PagesView, skip: int, rs: Records)
    requires
        keeps(v, skip, f),
        covers(v, rs),
        whole(redo(v.pages, rs)),
        0 <= skip < v.pages.len() ==> top(rs, skip) is Some,
    ensures
        trim(redo(pages_of(f), rs)) == trim(redo(v.pages, rs)),
{
    let (s, t) = (redo(v.pages, rs), redo(pages_of(f), rs));
    assert forall|b: int| 0 <= b < s.len() && b < mark(s) implies #[trigger] t[b] == s[b] by {
        if top(rs, b) is None {
            assert(s[b] is Some);
            assert(v.settled[b]);
            assert(page_of(b, f[b]) == v.pages[b]);
        }
    }
    lemma_trim_same(s, t);
}

/// From the images a call of `duo` can leave, recovery yields the pages under the one log or under the other.
proof fn lemma_gives(img: Image, n: u64, a: Records, b: Records, v: PagesView, skip: int)
    requires
        both(n, a, b, v, skip)(img),
        covers(v, a),
        covers(v, b),
        whole(redo(v.pages, a)),
        whole(redo(v.pages, b)),
        0 <= skip < v.pages.len() ==> top(a, skip) is Some && top(b, skip) is Some,
    ensures
        forall|r: Option<Pgs>| #[trigger] rec(img, r) ==> r == Some(trim(redo(v.pages, a))) || r == Some(trim(redo(v.pages, b))),
{
    lemma_file_gives(file_of(n, img), v, skip, a);
    lemma_file_gives(file_of(n, img), v, skip, b);
    assert forall|r: Option<Pgs>| #[trigger] rec(img, r) implies r == Some(trim(redo(v.pages, a))) || r == Some(
        trim(redo(v.pages, b)),
    ) by {
        if r is Some {
            let (m, rs) = choose|m: u64, rs: Records| #[trigger]
                laid(img, m) && #[trigger] recovers(log_of(m, img), rs) && r->0 == trim(redo(pages_of(file_of(m, img)), rs));
            lemma_laid(img, n, m);
        }
    }
}

/// A call of `duo` as a step of the history.
proof fn lemma_step(d0: DiskState, d1: DiskState, n: u64, a: Records, b: Records, v: PagesView, skip: int)
    requires
        steps(d0, d1, both(n, a, b, v, skip)),
        covers(v, a),
        covers(v, b),
        whole(redo(v.pages, a)),
        whole(redo(v.pages, b)),
        0 <= skip < v.pages.len() ==> top(a, skip) is Some && top(b, skip) is Some,
    ensures
        atomic(hist_of(d0.trace), hist_of(d1.trace), trim(redo(v.pages, a)), trim(redo(v.pages, b))),
{
    let (h0, h1) = (hist_of(d0.trace), hist_of(d1.trace));
    let p = both(n, a, b, v, skip);
    assert forall|k: int| 0 <= k < h0.len() implies #[trigger] h1[k] == h0[k] by {
        assert(d1.trace.take(d0.trace.len() as int)[k] == d1.trace[k]);
    }
    assert forall|k: int| h0.len() <= k < h1.len() implies possible(#[trigger] h1[k]) by {
        lemma_possible(d1.trace[k]);
    }
    assert forall|k: int, r: Option<Pgs>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(
        trim(redo(v.pages, a)),
    ) || r == Some(trim(redo(v.pages, b))) by {
        let m = d1.trace[k];
        assert(after_crash(m, r));
        let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
        assert(p(img));
        lemma_gives(img, n, a, b, v, skip);
    }
}

/// The device goes on.
proof fn lemma_on(d0: DiskState, d1: DiskState, d2: DiskState, p: spec_fn(Image) -> bool)
    requires
        steps(d0, d1, any()),
        steps(d1, d2, p),
    ensures
        steps(d0, d2, any()),
{
    lemma_steps_weaken(d1, d2, p, any());
    lemma_steps_trans(d0, d1, d2, any());
}

/// While a file is opened, and when that failed, a crash leads nowhere it could not lead before.
proof fn lemma_opened(d0: DiskState, d1: DiskState)
    requires
        d0.media.wf(),
        steps(d0, d1, opens(d0.media)),
        duo_sure(d0.media),
    ensures
        unhurt(d0, d1),
{
    assert forall|k: int| d0.trace.len() <= k < d1.trace.len() implies no_new(d0.media, #[trigger] d1.trace[k]) by {
        let m = d1.trace[k];
        lemma_possible(m);
        assert forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) implies after_crash(d0.media, r) by {
            let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
            assert(opens(d0.media)(img));
            assert(readable(img));
            assert(r is Some);
            let (o, rs) = choose|o: u64, rs: Records| #[trigger]
                laid(img, o) && #[trigger] recovers(log_of(o, img), rs) && r->0 == trim(redo(pages_of(file_of(o, img)), rs));
            let t = pages_of(file_of(o, img));
            assert(found(d0.media, o, rs, t));
            let base = choose|b: Image| #[trigger] d0.media.crash_image(b) && laid(b, o) && recovers(log_of(o, b), rs) && pages_of(
                file_of(o, b),
            ) == t;
            assert(rec(base, r));
        }
    }
}

// --- the volume ---

/// Bytes of a batch's record, checked not to overflow: a batch of `n` pages is refused beyond this.
pub const MAX_BATCH: usize = 1_000_000;

pub struct Vol<D: Disk> {
    duo: Duo<D>,
    /// What the log's records leave on each page.
    over: Table,
    /// Blocks the empty log has room for.
    cap: u64,
    /// Pages read from the file.
    cache: Cache,
}

impl<D: Disk> Vol<D> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.duo.inv()
        &&& self.cap + 1 == self.duo.n()
        &&& self.cap >= 2
        &&& self.duo.count() < usize::MAX
        &&& !self.dead() ==> self.ready()
    }

    pub closed spec fn ready(&self) -> bool {
        let rs = self.recs();
        &&& covers(self.duo.file(), self.duo.log()@.synced)
        &&& self.over.inv()
        &&& paged(self.over@, self.duo.count())
        &&& forall|b: int| 0 <= b < self.duo.count() ==> #[trigger] at(self.over@, b) == top(rs, b)
        &&& self.over@.len() * ENTRY <= encode(rs).len()
        &&& self.cache.clean() == self.clean()
    }

    /// The log's records, those that wait for a `sync` last.
    spec fn recs(&self) -> Records {
        self.duo.log()@.synced + self.duo.log()@.buffered
    }

    /// What a page read from the file is.
    spec fn clean(&self) -> Clean {
        Clean { pages: self.pgs(), faulty: self.faulty() }
    }

    pub closed spec fn dead(&self) -> bool {
        self.duo.dead()
    }

    /// Pages of the log held in memory.
    pub closed spec fn held(&self) -> nat {
        self.over@.len()
    }

    /// No more than the log has blocks, whatever the size of the file. Besides these the cache has at most `SETS * WAYS`.
    pub proof fn lemma_held(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.held() <= self.cap(),
    {
        self.duo.lemma_size();
        let (h, c) = (self.held() as int, self.cap() as int);
        assert(h <= c) by (nonlinear_arith)
            requires
                h * 4100 <= 4076 * c,
                0 <= c,
        ;
    }

    /// One of the devices may fail. The same over a volume's whole life.
    pub closed spec fn faulty(&self) -> bool {
        self.duo.faulty()
    }

    /// Blocks the empty log has room for. The same over a volume's whole life.
    pub closed spec fn cap(&self) -> nat {
        self.cap as nat
    }

    /// Blocks of the log not in use, those of the batches that wait for a `sync` among them.
    pub closed spec fn free(&self) -> int {
        self.duo.log().room()
    }

    /// Bytes of the log that wait for a `sync`.
    pub closed spec fn queue(&self) -> nat {
        encode(self.duo.log()@.buffered).len()
    }

    /// The committed pages.
    pub closed spec fn pgs(&self) -> Pgs {
        redo(self.duo.file().pages, self.recs())
    }

    /// What a read of page `b` of the file can find.
    pub closed spec fn gives(&self, b: int) -> ISet<Option<Seq<u8>>> {
        self.duo.file().gives[b]
    }

    /// Of pages that hold nothing, a read finds what it did in `o`.
    pub open spec fn calm(&self, o: &Self) -> bool {
        forall|b: int| 0 <= b < o.pgs().len() && o.pgs()[b] is None ==> #[trigger] self.gives(b) == o.gives(b)
    }

    /// `t` has the pages that hold something, and of each other page something a read may find.
    pub open spec fn picks(&self, t: Pgs) -> bool {
        &&& t.len() == self.pgs().len()
        &&& forall|b: int| 0 <= b < t.len() ==> if self.pgs()[b] is Some {
            #[trigger] t[b] == self.pgs()[b]
        } else {
            self.gives(b).contains(t[b])
        }
    }

    /// Whatever will be read of the pages that hold nothing yet, a crash at `m` could have left it, with the others.
    pub open spec fn came_from(&self, m: Media) -> bool {
        forall|t: Pgs| #[trigger] self.picks(t) ==> after_crash(m, Some(trim(t)))
    }

    /// So the pages as they are are one outcome; and if every outcome is whole, they are.
    pub proof fn lemma_came_from(&self, m: Media)
        requires
            self.inv(),
            !self.dead(),
            self.came_from(m),
        ensures
            after_crash(m, Some(trim(self.pgs()))),
    {
        self.duo.lemma_quiet();
        assert(self.picks(self.pgs())) by {
            assert forall|b: int| 0 <= b < self.pgs().len() && self.pgs()[b] is None implies self.gives(b).contains(#[trigger] self.pgs()[b]) by {
                assert(self.duo.file().pages[b] is None);
            }
        }
    }

    /// The pages a crash returns to: the committed ones when the last `sync` returned.
    pub closed spec fn safe(&self) -> Pgs {
        redo(self.duo.file().pages, self.duo.log()@.synced)
    }

    /// No batch waits for a `sync`.
    pub closed spec fn idle(&self) -> bool {
        self.duo.log()@.buffered.len() == 0
    }

    pub proof fn lemma_idle(&self)
        ensures
            self.safe().len() == self.pgs().len(),
            self.idle() ==> self.safe() == self.pgs(),
    {
        if self.idle() {
            assert(self.recs() =~= self.duo.log()@.synced);
        }
    }

    /// The device. Its `trace` is the past: every state it was in.
    pub closed spec fn dev(&self) -> DiskState {
        self.duo.dev()
    }

    pub proof fn lemma_dev(&self)
        requires
            self.inv(),
        ensures
            self.dead() == self.dev().dead,
            self.dev().trace.len() > 0,
            self.dev().trace.last() == self.dev().media,
            self.dev().faulty == self.faulty(),
            self.cap() >= 2,
    {
        self.duo.lemma_quiet();
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        ensures
            r@ == self.dev(),
    {
        self.duo.into_dev()
    }

    pub open spec fn hist(&self) -> History<Pgs> {
        hist_of(self.dev().trace)
    }

    pub proof fn lemma_durable(&self)
        requires
            self.inv(),
            !self.dead(),
            whole(self.safe()),
        ensures
            durable(self.hist(), trim(self.safe())),
    {
        self.duo.lemma_quiet();
        let (n, rs, v) = (self.duo.n(), self.duo.log()@.synced, self.duo.file());
        assert(self.hist().last() == outcomes(self.dev().media));
        assert forall|r: Option<Pgs>| #[trigger] self.hist().last().contains(r) implies r == Some(trim(self.safe())) by {
            assert(after_crash(self.dev().media, r));
            let img = choose|img: Image| #[trigger] self.dev().media.crash_image(img) && rec(img, r);
            assert(both(n, rs, rs, v, -1)(img));
            lemma_gives(img, n, rs, rs, v, -1);
        }
        lemma_possible(self.dev().media);
        let r = choose|r: Option<Pgs>| #[trigger] outcomes(self.dev().media).contains(r);
        assert(self.hist().last().contains(r));
    }

    /// A new volume on `dev` in which nothing is stored, with a log of `log` blocks; one block is the header and the rest are
    /// pages. Nothing is promised about a crash before it returns.
    pub fn create(dev: D, log: u64) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.idle()
                &&& v.pgs().len() == dev@.blocks() - 1 - log
                &&& v.cap() == log - 1 >= 4
                &&& v.faulty() == dev@.faulty
                &&& steps(dev@, v.dev(), any())
            },
            r is Err ==> dev@.faulty || log < 5 || log >= dev@.blocks() || dev@.blocks() > usize::MAX,
    {
        let n = dev.blocks();
        // the first commit of all, of up to three pages, must fit
        if log < 5 || log >= n || n > usize::MAX as u64 {
            return Err(DbError::Full);
        }
        let duo = match Duo::create(dev, log) {
            Ok(d) => d,
            Err(_) => return Err(DbError::Io),
        };
        proof {
            duo.lemma_quiet();
        }
        let ghost c = Clean { pages: redo(duo.file().pages, duo.log()@.synced), faulty: duo.faulty() };
        Ok(Vol { duo, over: Table::new(), cap: log - 1, cache: Cache::new(Ghost(c)) })
    }

    /// Opens a volume, whatever is on the device. The log is written back, and so durable from here on; pages it does not cover
    /// and that were in flight at the crash hold nothing until `settle`. If recovery is sure to succeed, or the device
    /// does not fail, what is found is what the crash could leave (`came_from`); and in the first case a crash meanwhile, or
    /// after this failed, has no outcome that one before could not.
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.idle()
                &&& v.faulty() == dev@.faulty
                &&& !dev@.faulty || duo_sure(dev@.media) ==> v.came_from(dev@.media)
                &&& steps(dev@, v.dev(), any())
                &&& duo_sure(dev@.media) ==> unhurt(dev@, v.dev())
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& duo_sure(dev@.media) ==> unhurt(dev@, e.dev@)
                &&& dev@.faulty || !duo_sure(dev@.media) || dev@.blocks() > usize::MAX
            },
    {
        let blocks = dev.blocks();
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        if blocks > usize::MAX as u64 {
            proof {
                lemma_steps_refl(d0, any());
            }
            return Err(NotOpened { why: DbError::Full, dev });
        }
        let (duo, recs) = match Duo::open(dev) {
            Ok(x) => x,
            Err((e, dev)) => {
                proof {
                    if duo_sure(m0) {
                        lemma_opened(d0, dev@);
                    }
                }
                let why = match e {
                    WalError::Corrupt => DbError::Corrupt,
                    _ => DbError::Io,
                };
                return Err(NotOpened { why, dev });
            },
        };
        let count = duo.len();
        proof {
            duo.lemma_quiet();
        }
        let over = replay(count as usize, recs);
        let cap = duo.log_len() - 1;
        let ghost c = Clean { pages: redo(duo.file().pages, duo.log()@.synced), faulty: duo.faulty() };
        let v = Vol { duo, over, cap, cache: Cache::new(Ghost(c)) };
        proof {
            assert(v.recs() =~= duo.log()@.synced);
            if !d0.faulty || duo_sure(m0) {
                assert forall|t: Pgs| #[trigger] v.picks(t) implies after_crash(m0, Some(trim(t))) by {
                    lemma_picked(duo.file(), duo.log()@.synced, v.pgs(), t, m0, duo.n());
                }
            }
            if duo_sure(m0) {
                lemma_opened(d0, duo.dev());
            }
        }
        Ok(v)
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            n == self.pgs().len(),
            n < usize::MAX,
    {
        proof {
            self.duo.lemma_quiet();
        }
        self.duo.len() as usize
    }

    /// Page `p`; what is returned for a page never stored is not specified.
    pub fn read(&self, p: u64) -> (r: Result<Vec<u8>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.pgs().len(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.pgs()[p as int] matches Some(x) ==> d@ == x),
            r matches Err(e) ==> e is Read || e is Corrupt,
            self.pgs()[p as int] is Some && r is Err ==> self.faulty(),
    {
        proof {
            self.duo.lemma_quiet();
            assert(at(self.over@, p as int) == top(self.recs(), p as int));
        }
        if let Some(d) = self.over.get(p) {
            return Ok(copy(d));
        }
        if let Some(d) = self.cache.get(p) {
            return Ok(d);
        }
        match self.duo.read(p) {
            Ok(d) => {
                self.cache.put(p, &d);
                Ok(d)
            },
            Err(PageError::Io) => Err(DbError::Read),
            Err(PageError::Corrupt) => Err(DbError::Corrupt),
        }
    }

    /// Reads page `p`, which the log does not have, from the file.
    fn look(&self, p: u64) -> (r: Result<Vec<u8>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.pgs().len(),
            !self.over@.contains_key(p),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.pgs()[p as int] matches Some(x) ==> d@ == x),
            r matches Ok(d) ==> self.faulty() || self.gives(p as int).contains(Some(d@)),
            r matches Err(e) ==> e is Read || e is Corrupt,
            self.pgs()[p as int] is Some && r is Err ==> self.faulty(),
    {
        proof {
            self.duo.lemma_quiet();
            assert(at(self.over@, p as int) == top(self.recs(), p as int));
        }
        match self.duo.read(p) {
            Ok(d) => Ok(d),
            Err(PageError::Io) => Err(DbError::Read),
            Err(PageError::Corrupt) => Err(DbError::Corrupt),
        }
    }

    /// Copies the log's pages into the file.
    fn fill(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
        ensures
            final(self).inv(),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).cap(),
            r is Ok ==> final(self).queue() == old(self).queue(),
            whole(old(self).pgs()) ==> atomic(old(self).hist(), final(self).hist(), trim(old(self).pgs()), trim(old(self).pgs())),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).idle()
                &&& final(self).calm(old(self))
                &&& final(self).pgs() == old(self).pgs()
                &&& forall|b: int| 0 <= b < final(self).duo.count() ==> #[trigger] final(self).duo.file().pages[b] == final(self).pgs()[b]
            },
    {
        let ghost s = self.pgs();
        let ghost rs = self.duo.log()@.synced;
        let ks = self.over.keys();
        let ghost n = self.duo.count();
        let mut i: usize = 0;
        proof {
            self.duo.lemma_quiet();
            lemma_steps_refl(self.dev(), any());
            assert(self.recs() =~= rs);
            self.lemma_held();
        }
        while i < ks.len()
            invariant
                i <= ks@.len() <= self.cap(),
                calls(old(self).dev(), self.dev()) <= i,
                n == self.duo.count(),
                n < usize::MAX,
                paged(self.over@, n),
                forall|j: int| 0 <= j < ks@.len() ==> self.over@.contains_key(#[trigger] ks@[j]),
                self.inv(),
                !self.dead(),
                self.pgs() == s,
                s == old(self).pgs(),
                self.over == old(self).over,
                self.cache == old(self).cache,
                self.cap == old(self).cap,
                self.faulty() == old(self).faulty(),
                self.duo.log()@.synced == rs,
                self.recs() == rs,
                self.idle(),
                self.calm(old(self)),
                steps(old(self).dev(), self.dev(), any()),
                whole(s) ==> atomic(old(self).hist(), self.hist(), trim(s), trim(s)),
                forall|j: int| 0 <= j < i ==> self.duo.file().pages[(#[trigger] ks@[j]) as int] == s[ks@[j] as int],
            decreases ks@.len() - i,
        {
            let p = ks[i];
            proof {
                self.duo.lemma_quiet();
                assert(self.over@.contains_key(p));
                assert(at(self.over@, p as int) == top(rs, p as int));
            }
            if let Some(d) = self.over.get(p) {
                let d = copy(d);
                let ghost o = *self;
                let r = self.duo.write(p, d);
                proof {
                    let v = o.duo.file();
                    self.duo.lemma_quiet();
                    lemma_on(old(self).dev(), o.dev(), self.dev(), both(o.duo.n(), rs, rs, v, p as int));
                    if whole(s) {
                        lemma_step(o.dev(), self.dev(), o.duo.n(), rs, rs, v, p as int);
                        lemma_atomic(old(self).hist(), o.hist(), self.hist(), trim(s));
                    }
                    if r is Ok {
                        let w = self.duo.file();
                        assert forall|b: int| 0 <= b < w.pages.len() && #[trigger] top(rs, b) is None && w.pages[b] is Some implies w.settled[b] by {
                            assert(v.settled[b]);
                        }
                        assert(self.pgs() =~= s);
                        assert forall|b: int| 0 <= b < s.len() && s[b] is None implies #[trigger] self.gives(b) == old(self).gives(b) by {
                            assert(top(rs, b) is None);
                            assert(o.gives(b) == old(self).gives(b));
                        }
                    }
                }
                if r.is_err() {
                    return Err(DbError::Io);
                }
            }
            i += 1;
        }
        let ghost o = *self;
        proof {
            o.duo.lemma_quiet();
            assert forall|b: int| 0 <= b < n implies #[trigger] o.duo.file().pages[b] == s[b] by {
                assert(at(self.over@, b) == top(rs, b));
                if top(rs, b) is Some {
                    assert(self.over@.contains_key(b as u64));
                    let j = choose|j: int| 0 <= j < ks@.len() && ks@[j] == b as u64;
                    assert(o.duo.file().pages[ks@[j] as int] == s[b]);
                }
            }
        }
        Ok(())
    }

    /// Copies the log's pages into the file, then empties the log.
    fn checkpoint(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
        ensures
            final(self).inv(),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).cap() + 3,
            r is Ok ==> final(self).queue() == 0 && final(self).free() == final(self).cap(),
            r is Ok ==> final(self).idle() && final(self).calm(old(self)),
            whole(old(self).pgs()) ==> atomic(old(self).hist(), final(self).hist(), trim(old(self).pgs()), trim(old(self).pgs())),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).duo.log().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        let ghost s = self.pgs();
        let r = self.fill();
        r?;
        let ghost o = *self;
        proof {
            o.duo.lemma_quiet();
            assert(self.recs() =~= self.duo.log()@.synced);
        }
        let ghost rs = self.duo.log()@.synced;
        let r = self.duo.flush();
        proof {
            self.duo.lemma_quiet();
            lemma_on(old(self).dev(), o.dev(), self.dev(), both(o.duo.n(), rs, rs, o.duo.file(), -1));
            if whole(s) {
                lemma_step(o.dev(), self.dev(), o.duo.n(), rs, rs, o.duo.file(), -1);
                lemma_atomic(old(self).hist(), o.hist(), self.hist(), trim(s));
            }
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        let ghost o1 = o;
        let ghost o = *self;
        proof {
            o.duo.lemma_quiet();
            assert(o.duo.file().pages =~= s);
            assert(redo(s, Seq::empty()) =~= s);
            assert(self.pgs() =~= s);
        }
        let r = self.duo.reset();
        self.over = Table::new();
        proof {
            self.duo.lemma_quiet();
            if r is Ok {
                assert(self.recs() =~= Seq::empty());
                assert(self.pgs() =~= s);
            }
            lemma_on(old(self).dev(), o.dev(), self.dev(), both(o.duo.n(), Seq::empty(), rs, o.duo.file(), -1));
            if whole(s) {
                lemma_step(o.dev(), self.dev(), o.duo.n(), Seq::empty(), rs, o.duo.file(), -1);
                lemma_atomic(old(self).hist(), o.hist(), self.hist(), trim(s));
            }
            if r is Ok {
                assert forall|b: int| 0 <= b < s.len() && s[b] is None implies #[trigger] self.gives(b) == old(self).gives(b) by {
                    assert(o1.gives(b) == old(self).gives(b));
                }
            }
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        Ok(())
    }

    /// The empty log has room for a batch of `n` pages.
    pub open spec fn takes(&self, n: nat) -> bool {
        takes(self.cap(), n)
    }

    /// The most pages one batch can have, or a number near it.
    fn batch(&self) -> (n: usize)
        ensures
            n > 0 ==> self.takes(n as nat),
            self.cap() >= 2 ==> n > 0,
    {
        let c = if self.cap < 1_000_000 { self.cap } else { 1_000_000 };
        if c < 2 {
            return 0;
        }
        let n = (c * DATA as u64 - 4) / ENTRY as u64;
        assert(n >= 1 && (4 + n * ENTRY + DATA - 1) / DATA as int <= c) by (nonlinear_arith)
            requires
                2 <= c <= 1_000_000,
                n == (c * DATA - 4) / ENTRY as int,
                DATA == 4076,
                ENTRY == 4100,
        ;
        assert(n <= MAX_BATCH) by (nonlinear_arith)
            requires
                2 <= c <= 1_000_000,
                n == (c * DATA - 4) / ENTRY as int,
                DATA == 4076,
                ENTRY == 4100,
                MAX_BATCH == 1_000_000,
        ;
        n as usize
    }

    /// Makes the first `n` pages known: each was read once and holds what was read. A page that was in flight at a crash may be
    /// read differently each time, and in a page file this database did not write a block with a wrong checksum may look right
    /// by damage in one read. So whatever is taken from the page file is written back, through the log, as recovery does
    /// with the log's own blocks. It changes nothing in a file whose every page that counts is there.
    pub fn settle(&mut self, n: usize) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
            n <= old(self).pgs().len(),
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            steps(old(self).dev(), final(self).dev(), any()),
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).idle()
                &&& stored_to(final(self).pgs(), n as int)
                &&& fills(old(self).pgs(), final(self).pgs())
                &&& !old(self).faulty() || some_to(old(self).pgs(), n as int) ==> forall|m: Media| #[trigger]
                    old(self).came_from(m) ==> final(self).came_from(m)
            },
            some_to(old(self).pgs(), n as int) && whole(old(self).pgs()) ==> {
                &&& atomic(old(self).hist(), final(self).hist(), trim(old(self).pgs()), trim(old(self).pgs()))
                &&& r is Ok ==> final(self).pgs() == old(self).pgs()
            },
            r is Err ==> old(self).faulty() || !some_to(old(self).pgs(), n as int) || old(self).cap() < 2,
    {
        let ghost s = self.pgs();
        let ghost some = some_to(s, n as int);
        let ghost all = some && whole(s);
        let ghost sees = some || !self.faulty();
        proof {
            lemma_steps_refl(self.dev(), any());
        }
        let most = self.batch();
        let mut b: usize = 0;
        while b < n
            invariant
                b <= n <= s.len(),
                self.inv(),
                !self.dead(),
                self.idle(),
                s == old(self).pgs(),
                some == some_to(s, n as int),
                all == (some && whole(s)),
                sees == (some || !old(self).faulty()),
                self.pgs().len() == s.len(),
                self.faulty() == old(self).faulty(),
                self.cap() == old(self).cap(),
                steps(old(self).dev(), self.dev(), any()),
                most > 0 ==> self.takes(most as nat),
                self.cap() >= 2 ==> most > 0,
                some ==> self.pgs() == s,
                sees ==> forall|m: Media| #[trigger] old(self).came_from(m) ==> self.came_from(m),
                all ==> atomic(old(self).hist(), self.hist(), trim(s), trim(s)),
                stored_to(self.pgs(), b as int),
                fills(s, self.pgs()),
            decreases n - b,
        {
            let mut ws: Vec<(u64, Vec<u8>)> = Vec::new();
            let b0 = b;
            while b < n && ws.len() < most
                invariant
                    b0 <= b <= n <= s.len(),
                    b > b0 || ws@.len() == 0,
                    self.inv(),
                    !self.dead(),
                    self.idle(),
                    s == old(self).pgs(),
                    some == some_to(s, n as int),
                    all == (some && whole(s)),
                    sees == (some || !old(self).faulty()),
                    self.pgs().len() == s.len(),
                    self.faulty() == old(self).faulty(),
                    self.cap() == old(self).cap(),
                    steps(old(self).dev(), self.dev(), any()),
                    all ==> atomic(old(self).hist(), self.hist(), trim(s), trim(s)),
                    some ==> self.pgs() == s,
                    ws@.len() <= most,
                    stored_to(self.pgs(), b0 as int),
                    fills(s, self.pgs()),
                    self.read_as(ws@, b as int),
                    forall|c: int| 0 <= c < b ==> (#[trigger] self.pgs()[c] matches Some(d) && d.len() == PAGE) || last_write(ws@, c) is Some,
                decreases n - b,
            {
                proof {
                    self.duo.lemma_quiet();
                }
                if self.over.get(b as u64).is_none() {
                    let d = self.look(b as u64)?;
                    let ghost w0 = ws@;
                    ws.push((b as u64, d));
                    proof {
                        assert(ws@.drop_last() =~= w0);
                    }
                } else {
                    assert(at(self.over@, b as int) == top(self.recs(), b as int));
                }
                b += 1;
            }
            if b == b0 {
                return Err(DbError::TooBig);
            }
            if ws.len() > 0 {
                let ghost o = *self;
                let ghost w = ws@;
                proof {
                    lemma_takes(ws@.len(), most as nat);
                    o.lemma_read_as(w, b as int);
                    if some {
                        assert(put_all(o.pgs(), w) =~= o.pgs());
                    }
                }
                let r = self.commit(ws);
                proof {
                    lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
                    if all {
                        lemma_atomic(old(self).hist(), o.hist(), self.hist(), trim(s));
                    }
                    if r is Ok && sees {
                        assert forall|m: Media| #[trigger] old(self).came_from(m) implies self.came_from(m) by {
                            assert(o.came_from(m));
                            Self::lemma_known(&o, self, w, m);
                        }
                    }
                }
                r?;
            }
        }
        Ok(())
    }

    /// `ws` are pages below `n` as they were read from the file.
    spec fn read_as(&self, ws: Seq<(u64, Vec<u8>)>, n: int) -> bool {
        forall|j: int| 0 <= j < ws.len() ==> {
            let (b, d) = ((#[trigger] ws[j]).0 as int, ws[j].1@);
            &&& b < n
            &&& d.len() == PAGE
            &&& self.pgs()[b] matches Some(x) ==> x == d
            &&& self.pgs()[b] is None ==> self.faulty() || self.gives(b).contains(Some(d))
        }
    }

    proof fn lemma_read_as(&self, ws: Seq<(u64, Vec<u8>)>, n: int)
        requires
            self.read_as(ws, n),
            n <= self.pgs().len(),
        ensures
            forall|c: int| 0 <= c < self.pgs().len() && #[trigger] last_write(ws, c) is Some ==> {
                let d = last_write(ws, c)->0;
                &&& c < n
                &&& d.len() == PAGE
                &&& self.pgs()[c] matches Some(x) ==> x == d
                &&& self.pgs()[c] is None ==> self.faulty() || self.gives(c).contains(Some(d))
            },
    {
        assert forall|c: int| 0 <= c < self.pgs().len() && #[trigger] last_write(ws, c) is Some implies {
            let d = last_write(ws, c)->0;
            &&& c < n
            &&& d.len() == PAGE
            &&& self.pgs()[c] matches Some(x) ==> x == d
            &&& self.pgs()[c] is None ==> self.faulty() || self.gives(c).contains(Some(d))
        } by {
            lemma_last_write(ws, c);
        }
    }

    /// Pages that held nothing now hold what was read.
    proof fn lemma_known(o: &Self, s: &Self, ws: Seq<(u64, Vec<u8>)>, m: Media)
        requires
            o.came_from(m),
            s.calm(o),
            s.pgs() == put_all(o.pgs(), ws),
            forall|c: int| 0 <= c < o.pgs().len() && #[trigger] last_write(ws, c) is Some ==> {
                let d = last_write(ws, c)->0;
                &&& o.pgs()[c] matches Some(x) ==> x == d
                &&& o.pgs()[c] is None ==> o.gives(c).contains(Some(d))
            },
        ensures
            s.came_from(m),
    {
        assert forall|t: Pgs| #[trigger] s.picks(t) implies after_crash(m, Some(trim(t))) by {
            assert forall|b: int| 0 <= b < t.len() implies if o.pgs()[b] is Some {
                #[trigger] t[b] == o.pgs()[b]
            } else {
                o.gives(b).contains(t[b])
            } by {
                assert(s.pgs()[b] == or(last_write(ws, b), o.pgs()[b]));
                if s.pgs()[b] is Some {
                    assert(t[b] == s.pgs()[b]);
                }
                if o.pgs()[b] is None {
                    assert(s.gives(b) == o.gives(b));
                }
            }
            assert(o.picks(t));
        }
    }

    /// `append`, then `sync`.
    pub fn commit(&mut self, ws: Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            whole(old(self).pgs()) && whole(put_all(old(self).pgs(), ws@)) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).pgs()),
                trim(put_all(old(self).pgs(), ws@)),
            ),
            r is Ok ==> final(self).calm(old(self)),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == put_all(old(self).pgs(), ws@),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
            },
    {
        let ghost s = self.pgs();
        let ghost t = put_all(s, ws@);
        proof {
            self.lemma_idle();
        }
        let r = self.append(ws);
        let ghost o = *self;
        proof {
            if r is Err && whole(s) {
                lemma_either(old(self).hist(), self.hist(), trim(s), trim(s), trim(t));
            }
        }
        r?;
        let r = self.sync();
        proof {
            lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
            if whole(s) && whole(t) {
                lemma_atomic_trans(old(self).hist(), o.hist(), self.hist(), trim(s), trim(s), trim(t));
            }
        }
        r
    }

    /// Commits all of `ws` or none of it. A crash still returns to `safe`, which a `sync` brings up to here; if the log has no
    /// room this does so itself, for the batches before this one, and says so. A batch larger than the log is refused.
    /// The device is not touched but for that.
    pub fn append(&mut self, ws: Vec<(u64, Vec<u8>)>) -> (r: Result<bool, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            whole(old(self).safe()) && whole(old(self).pgs()) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).safe()),
                trim(old(self).pgs()),
            ),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= append_calls(ws@.len(), old(self).queue(), old(self).free(), old(self).cap()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r matches Ok(flushed) ==> {
                &&& !final(self).dead()
                &&& final(self).calm(old(self))
                &&& final(self).pgs() == put_all(old(self).pgs(), ws@)
                &&& flushed ==> final(self).safe() == old(self).pgs()
                &&& flushed ==> !stays(ws@.len(), old(self).queue(), old(self).free())
                &&& final(self).queue() == queued(ws@.len(), if flushed { 0 } else { old(self).queue() })
                &&& final(self).free() == if flushed { final(self).cap() as int } else { old(self).free() }
                &&& !flushed ==> final(self).safe() == old(self).safe() && final(self).dev() == old(self).dev()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
            },
    {
        proof {
            lemma_steps_refl(self.dev(), any());
        }
        let n = ws.len();
        if n > MAX_BATCH || (4 + n as u64 * ENTRY as u64 + DATA as u64 - 1) / DATA as u64 > self.cap {
            return Err(DbError::TooBig);
        }
        let rec = record(&ws);
        let r = self.duo.append(rec.as_slice());
        if r.is_ok() {
            proof {
                assert(self.duo.log()@.buffered == old(self).duo.log()@.buffered.push(rec@));
            }
            self.took(ws, Ghost(*old(self)), Ghost(rec@));
            return Ok(false);
        }
        proof {
            assert(self.duo.log()@.buffered == old(self).duo.log()@.buffered);
            assert(self.recs() == old(self).recs());
            assert(self.inv() && !self.dead() && self.pgs() == old(self).pgs() && self.safe() == old(self).safe());
        }
        self.make_room()?;
        let ghost o = *self;
        proof {
            assert(encode(Seq::<Seq<u8>>::empty()).len() == 0);
            assert(self.duo.log()@.buffered =~= Seq::empty());
            o.lemma_idle();
        }
        let r = self.duo.append(rec.as_slice());
        assert(r is Ok);
        self.took(ws, Ghost(o), Ghost(rec@));
        Ok(true)
    }

    /// Everything is durable and in the file, and the log empty.
    fn make_room(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            whole(old(self).safe()) && whole(old(self).pgs()) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).safe()),
                trim(old(self).pgs()),
            ),
            r is Ok ==> final(self).calm(old(self)),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= sync_calls(old(self).queue()) + old(self).cap() + 3,
            r is Ok ==> final(self).queue() == 0 && final(self).free() == final(self).cap(),
            final(self).faulty() == old(self).faulty(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs() && final(self).duo.log().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    {
        let r = self.sync();
        r?;
        let ghost o = *self;
        let r = self.checkpoint();
        proof {
            lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
            if whole(old(self).safe()) && whole(o.pgs()) {
                lemma_atomic_trans(old(self).hist(), o.hist(), self.hist(), trim(old(self).safe()), trim(o.pgs()), trim(o.pgs()));
            }
        }
        r
    }

    /// What is in memory follows the log, which took the record of `ws` in state `o`.
    fn took(&mut self, ws: Vec<(u64, Vec<u8>)>, Ghost(o): Ghost<Self>, Ghost(rec): Ghost<Seq<u8>>)
        requires
            o.inv(),
            !o.dead(),
            old(self).duo.inv(),
            old(self).duo.dev() == o.duo.dev(),
            old(self).duo.n() == o.duo.n(),
            old(self).duo.count() == o.duo.count(),
            old(self).duo.file() == o.duo.file(),
            old(self).duo.log()@.synced == o.duo.log()@.synced,
            old(self).duo.log()@.buffered == o.duo.log()@.buffered.push(rec),
            old(self).over == o.over,
            old(self).cap == o.cap,
            old(self).cache == o.cache,
            rec.len() == ws@.len() * ENTRY,
            forall|b: int| #[trigger] rec_top(rec, b) == last_write(ws@, b),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < o.pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).dev() == o.dev(),
            final(self).queue() == queued(ws@.len(), o.queue()),
            final(self).free() == old(self).duo.log().room(),
            final(self).cap == o.cap,
            final(self).safe() == o.safe(),
            final(self).pgs() == put_all(o.pgs(), ws@),
            final(self).pgs().len() == o.pgs().len(),
            final(self).calm(&o),
            final(self).faulty() == o.faulty(),
    {
        let ghost rs = o.recs();
        proof {
            assert(self.recs() =~= rs.push(rec));
            assert forall|b: int| #[trigger] top(rs.push(rec), b) == or(last_write(ws@, b), top(rs, b)) by {
                lemma_top_push(rs, rec, b);
            }
            self.duo.lemma_quiet();
            assert(self.pgs() =~= put_all(o.pgs(), ws@));
            lemma_forget(o.pgs(), ws@, self.faulty());
            assert(rs.push(rec).drop_last() =~= rs);
        }
        let ghost k = ws@.len();
        self.cache.forget(&ws, Ghost(self.clean()));
        keep(&mut self.over, ws, Ghost(self.duo.count()));
        proof {
            assert(encode(self.recs()).len() == encode(rs).len() + 4 + k * ENTRY);
            let b = o.duo.log()@.buffered;
            assert(b.push(rec).drop_last() =~= b);
            assert(encode(b.push(rec)).len() == encode(b).len() + 4 + rec.len());
        }
    }

    /// Makes every batch durable. It costs nothing when all are.
    pub fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            whole(old(self).safe()) && whole(old(self).pgs()) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).safe()),
                trim(old(self).pgs()),
            ),
            r is Ok ==> forall|b: int| 0 <= b < old(self).pgs().len() ==> #[trigger] final(self).gives(b) == old(self).gives(b),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= sync_calls(old(self).queue()),
            r is Ok ==> final(self).queue() == 0 && final(self).free() == old(self).free() - sync_blocks(old(self).queue()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs(),
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
            old(self).idle() ==> r is Ok && final(self).dev() == old(self).dev(),
    {
        proof {
            lemma_steps_refl(self.dev(), any());
            lemma_no_records(self.duo.log()@.buffered);
        }
        if self.duo.idle() {
            return Ok(());
        }
        let ghost o = *self;
        let r = self.duo.sync();
        proof {
            let (a, b) = (o.duo.log()@.synced, o.recs());
            o.duo.lemma_quiet();
            self.duo.lemma_quiet();
            assert forall|x: int| 0 <= x < o.duo.count() && #[trigger] top(b, x) is None && o.duo.file().pages[x] is Some implies o.duo.file().settled[x] by {
                lemma_top_more(a, o.duo.log()@.buffered, x);
            }
            lemma_on(o.dev(), o.dev(), self.dev(), both(o.duo.n(), a, b, o.duo.file(), -1));
            if whole(o.safe()) && whole(o.pgs()) {
                lemma_step(o.dev(), self.dev(), o.duo.n(), a, b, o.duo.file(), -1);
            }
            if r is Ok {
                assert(self.recs() =~= b);
            }
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        Ok(())
    }
}

/// What `a` says of a page, no more records unsay.
proof fn lemma_top_more(a: Records, b: Records, x: int)
    ensures
        top(a + b, x) is None ==> top(a, x) is None,
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_top_more(a, b.drop_last(), x);
        lemma_top_push(a + b.drop_last(), b.last(), x);
        assert((a + b.drop_last()).push(b.last()) =~= a + b);
    }
}

/// Reading the pages the log does not have, whichever they are, gives with it what a crash could have left.
proof fn lemma_picked(v: PagesView, rs: Records, s: Pgs, t: Pgs, m: Media, n: u64)
    requires
        s == redo(v.pages, rs),
        v.gives.len() == v.pages.len(),
        t.len() == s.len(),
        forall|b: int| 0 <= b < v.pages.len() ==> #[trigger] v.gives[b].contains(v.pages[b]),
        forall|b: int| 0 <= b < t.len() ==> if s[b] is Some {
            #[trigger] t[b] == s[b]
        } else {
            v.gives[b].contains(t[b])
        },
        forall|u: Pgs| #[trigger] picks(v, u) ==> found(m, n, rs, u),
    ensures
        after_crash(m, Some(trim(t))),
{
    let u = Seq::new(
        t.len(),
        |b: int|
            if s[b] is Some {
                v.pages[b]
            } else {
                t[b]
            },
    );
    assert(picks(v, u)) by {
        assert forall|b: int| 0 <= b < u.len() implies #[trigger] v.gives[b].contains(u[b]) by {
            assert(v.gives[b].contains(v.pages[b]));
            if s[b] is None {
                assert(v.gives[b].contains(t[b]));
            }
        }
    }
    assert(redo(u, rs) =~= t);
    assert(found(m, n, rs, u));
    let img = choose|img: Image| #[trigger] m.crash_image(img) && laid(img, n) && recovers(log_of(n, img), rs) && pages_of(
        file_of(n, img),
    ) == u;
    assert(rec(img, Some(trim(t))));
}

/// Fewer outcomes are fewer.
proof fn lemma_either(h0: History<Pgs>, h1: History<Pgs>, s: Pgs, a: Pgs, b: Pgs)
    requires
        atomic(h0, h1, s, a),
        a == s || a == b,
    ensures
        atomic(h0, h1, s, b),
{
}

/// The log's record of a batch.
fn record(ws: &Vec<(u64, Vec<u8>)>) -> (rec: Vec<u8>)
    requires
        ws@.len() <= MAX_BATCH,
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).1@.len() == PAGE,
    ensures
        rec@.len() == ws@.len() * ENTRY,
        forall|b: int| #[trigger] rec_top(rec@, b) == last_write(ws@, b),
{
    let n = ws.len();
    let mut rec: Vec<u8> = Vec::with_capacity(n * ENTRY);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == ws@.len(),
            n <= MAX_BATCH,
            rec@.len() == i * ENTRY,
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).1@.len() == PAGE,
            forall|b: int| #[trigger] rec_top(rec@, b) == last_write(ws@.take(i as int), b),
        decreases n - i,
    {
        proof {
            assert(ws@.take(i + 1).drop_last() =~= ws@.take(i as int));
            assert(ws@.take(i + 1).last() == ws@[i as int]);
            assert((i * 4100) % 4100 == 0) by (nonlinear_arith);
        }
        push_entry(&mut rec, ws[i].0, &ws[i].1);
        i += 1;
    }
    proof {
        assert(ws@.take(n as int) =~= ws@);
    }
    rec
}

/// The first `n` pages hold something.
pub open spec fn some_to(s: Pgs, n: int) -> bool {
    forall|b: int| 0 <= b < n ==> #[trigger] s[b] is Some
}

/// `t` holds whatever `s` does, and perhaps more.
pub open spec fn fills(s: Pgs, t: Pgs) -> bool {
    forall|b: int| 0 <= b < s.len() && s[b] is Some ==> #[trigger] t[b] == s[b]
}

/// The first `n` pages hold whole pages.
pub open spec fn stored_to(s: Pgs, n: int) -> bool {
    forall|b: int| 0 <= b < n ==> (#[trigger] s[b] matches Some(d) && d.len() == PAGE)
}

/// What `last_write` finds is in the list.
pub proof fn lemma_last_write(ws: Seq<(u64, Vec<u8>)>, b: int)
    requires
        last_write(ws, b) is Some,
    ensures
        exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == b && ws[j].1@ == last_write(ws, b)->0,
    decreases ws.len(),
{
    if ws.last().0 == b {
        assert(ws[ws.len() - 1].0 == b);
    } else {
        lemma_last_write(ws.drop_last(), b);
        let j = choose|j: int| 0 <= j < ws.len() - 1 && (#[trigger] ws.drop_last()[j]).0 == b && ws.drop_last()[j].1@
            == last_write(ws, b)->0;
        assert(ws[j].0 == b);
    }
}

/// Bytes that wait for a `sync` when a batch of `n` pages comes after `queue` of them.
pub open spec fn queued(n: nat, queue: nat) -> nat {
    (queue + 4 + n * ENTRY) as nat
}

/// A batch of `n` pages can wait too: the log has room for all that waits.
pub open spec fn stays(n: nat, queue: nat, free: int) -> bool {
    queued(n, queue) + DATA <= usize::MAX && chunks_len(queued(n, queue)) <= free
}

/// Blocks a `sync` fills when `queue` bytes wait.
pub open spec fn sync_blocks(queue: nat) -> nat {
    if queue == 0 {
        0
    } else {
        chunks_len(queue)
    }
}

/// The most writes and flushes a `sync` makes when `queue` bytes wait: their blocks and three to end them.
pub open spec fn sync_calls(queue: nat) -> nat {
    if queue == 0 {
        0
    } else {
        sync_blocks(queue) + 3
    }
}

/// The most writes and flushes an `append` of `n` pages makes when `free` of the log's `cap` blocks are not in use: none, but
/// when the log is full a `sync` and a checkpoint, which writes each page in the log once.
pub open spec fn append_calls(n: nat, queue: nat, free: int, cap: nat) -> nat {
    if stays(n, queue, free) {
        0
    } else {
        sync_calls(queue) + cap + 3
    }
}

/// A smaller batch costs no more.
pub proof fn lemma_append_calls(n: nat, m: nat, queue: nat, free: int, cap: nat)
    requires
        n <= m,
    ensures
        append_calls(n, queue, free, cap) <= append_calls(m, queue, free, cap),
        queued(n, queue) <= queued(m, queue),
{
    assert(n * ENTRY <= m * ENTRY) by (nonlinear_arith)
        requires
            n <= m,
            ENTRY == 4100,
    ;
    lemma_chunks_more(queued(n, queue), queued(m, queue));
}

/// No bytes, no records.
proof fn lemma_no_records(rs: Records)
    ensures
        encode(rs).len() == 0 <==> rs.len() == 0,
{
    reveal_with_fuel(encode, 1);
}

/// An empty log of `cap` blocks has room for a batch of `n` pages.
pub open spec fn takes(cap: nat, n: nat) -> bool {
    n <= MAX_BATCH && (4 + n * ENTRY + DATA - 1) / DATA as int <= cap
}

/// A smaller batch takes no more room.
pub proof fn lemma_takes(n: nat, m: nat)
    requires
        n <= m,
    ensures
        forall|cap: nat| #[trigger] takes(cap, m) ==> takes(cap, n),
        (4 + n * ENTRY + DATA - 1) / DATA as int <= (4 + m * ENTRY + DATA - 1) / DATA as int,
{
    assert((4 + n * ENTRY + DATA - 1) / DATA as int <= (4 + m * ENTRY + DATA - 1) / DATA as int) by (nonlinear_arith)
        requires
            n <= m,
            DATA == 4076,
            ENTRY == 4100,
    ;
}

/// States that recover `s`, then states that recover `s` or `t`.
proof fn lemma_atomic(h0: History<Pgs>, h1: History<Pgs>, h2: History<Pgs>, s: Pgs)
    requires
        atomic(h0, h1, s, s),
    ensures
        forall|t: Pgs| #[trigger] atomic(h1, h2, s, t) ==> atomic(h0, h2, s, t),
{
    assert forall|t: Pgs| #[trigger] atomic(h1, h2, s, t) implies atomic(h0, h2, s, t) by {
        dbspec::lift::lemma_atomic_trans(h0, h1, h2, s, s, t);
    }
}

/// Pages a batch does not write are as they were.
proof fn lemma_forget(s: Pgs, ws: Seq<(u64, Vec<u8>)>, faulty: bool)
    ensures
        forall|k: u64, d: Seq<u8>| #[trigger] (Clean { pages: s, faulty }).ok(k, d) && !among(ws, k) ==> (Clean {
            pages: put_all(s, ws),
            faulty,
        }).ok(k, d),
{
    assert forall|k: u64, d: Seq<u8>| #[trigger] (Clean { pages: s, faulty }).ok(k, d) && !among(ws, k) implies (Clean {
        pages: put_all(s, ws),
        faulty,
    }).ok(k, d) by {
        if last_write(ws, k as int) is Some {
            lemma_last_write(ws, k as int);
        }
    }
}

/// A table of the volume's pages is never too full for one more.
proof fn lemma_room(t: Table, n: nat)
    requires
        paged(t@, n),
        n < usize::MAX,
    ensures
        t@.len() < usize::MAX,
{
    lemma_fewer(t@, n);
}

/// Does the records over, in order; an entry for a page not among the `n` of the volume is passed over.
fn replay(n: usize, recs: Vec<Vec<u8>>) -> (r: Table)
    requires
        n < usize::MAX,
    ensures
        r.inv(),
        paged(r@, n as nat),
        forall|b: int| 0 <= b < n ==> #[trigger] at(r@, b) == top(recs@.map_values(|x: Vec<u8>| x@), b),
        r@.len() * ENTRY <= encode(recs@.map_values(|x: Vec<u8>| x@)).len(),
{
    let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
    let mut over = Table::new();
    let mut i: usize = 0;
    while i < recs.len()
        invariant
            i <= recs@.len(),
            n < usize::MAX,
            rs == recs@.map_values(|x: Vec<u8>| x@),
            over.inv(),
            paged(over@, n as nat),
            forall|b: int| 0 <= b < n ==> #[trigger] at(over@, b) == top(rs.take(i as int), b),
            over@.len() * ENTRY <= encode(rs.take(i as int)).len(),
        decreases recs@.len() - i,
    {
        let r = &recs[i];
        let ghost was = rs.take(i as int);
        let mut j: usize = 0;
        proof {
            assert(r@.skip(0) =~= r@);
        }
        while r.len() - j >= ENTRY
            invariant
                j <= r@.len(),
                n < usize::MAX,
                over.inv(),
                paged(over@, n as nat),
                forall|b: int| 0 <= b < n ==> or(#[trigger] rec_top(r@.skip(j as int), b), at(over@, b)) == or(rec_top(r@, b), top(was, b)),
                over@.len() * ENTRY <= encode(was).len() + j,
            decreases r@.len() - j,
        {
            let ghost e = r@.skip(j as int);
            let (lo, hi) = (read_le32(r.as_slice(), j), read_le32(r.as_slice(), j + 4));
            proof {
                lemma_word(lo);
                lemma_word(hi);
                assert(e.subrange(0, 4) =~= r@.subrange(j as int, j + 4));
                assert(e.subrange(4, 8) =~= r@.subrange(j + 4, j + 8));
                assert(e.skip(ENTRY as int) =~= r@.skip(j + ENTRY));
                lemma_room(over, n as nat);
            }
            let id = lo as u64 + 0x1_0000_0000 * hi as u64;
            let ghost o = over@;
            if id < n as u64 {
                let mut d: Vec<u8> = Vec::with_capacity(PAGE);
                d.extend_from_slice(vstd::slice::slice_subrange(r.as_slice(), j + 8, j + ENTRY));
                proof {
                    assert(d@ =~= ent_page(e));
                }
                over.set(id, d);
            }
            j += ENTRY;
            proof {
                assert forall|b: int| 0 <= b < n implies or(#[trigger] rec_top(r@.skip(j as int), b), at(over@, b)) == or(
                    rec_top(r@, b),
                    top(was, b),
                ) by {
                    assert(or(rec_top(e, b), at(o, b)) == or(rec_top(r@, b), top(was, b)));
                }
            }
        }
        proof {
            assert(rs.take(i + 1).drop_last() =~= was);
            assert(rs.take(i + 1).last() == r@);
            assert forall|b: int| 0 <= b < n implies #[trigger] at(over@, b) == top(rs.take(i + 1), b) by {
                assert(rec_top(r@.skip(j as int), b) is None);
            }
        }
        i += 1;
    }
    proof {
        assert(rs.take(i as int) =~= rs);
    }
    over
}

/// Moves the pages of a batch into the overlay.
fn keep(over: &mut Table, ws: Vec<(u64, Vec<u8>)>, Ghost(n): Ghost<nat>)
    requires
        n < usize::MAX,
        old(over).inv(),
        paged(old(over)@, n),
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < n && ws@[j].1@.len() == PAGE,
    ensures
        final(over).inv(),
        paged(final(over)@, n),
        forall|b: int| 0 <= b < n ==> #[trigger] at(final(over)@, b) == or(last_write(ws@, b), at(old(over)@, b)),
        final(over)@.len() <= old(over)@.len() + ws@.len(),
{
    let ghost w0 = ws@;
    let mut ws = ws;
    let m = ws.len();
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m == ws@.len() == w0.len(),
            n < usize::MAX,
            over.inv(),
            paged(over@, n),
            over@.len() <= old(over)@.len() + i,
            forall|j: int| i <= j < m ==> #[trigger] ws@[j] == w0[j],
            forall|j: int| 0 <= j < m ==> (#[trigger] w0[j]).0 < n && w0[j].1@.len() == PAGE,
            forall|b: int| 0 <= b < n ==> #[trigger] at(over@, b) == or(last_write(w0.take(i as int), b), at(old(over)@, b)),
        decreases m - i,
    {
        let mut x: (u64, Vec<u8>) = (0, Vec::new());
        ws.set_and_swap(i, &mut x);
        proof {
            assert(x == w0[i as int]);
            assert(w0.take(i + 1).drop_last() =~= w0.take(i as int));
            assert(w0.take(i + 1).last() == w0[i as int]);
            lemma_room(*over, n);
        }
        let ghost (o, k, y) = (over@, x.0, x.1@);
        over.set(x.0, x.1);
        proof {
            assert forall|b: int| 0 <= b < n implies #[trigger] at(over@, b) == or(last_write(w0.take(i + 1), b), at(old(over)@, b)) by {
                assert(at(o, b) == or(last_write(w0.take(i as int), b), at(old(over)@, b)));
                assert(at(over@, b) == if b == k { Some(y) } else { at(o, b) });
            }
        }
        i += 1;
    }
    proof {
        assert(w0.take(m as int) =~= w0);
    }
}

pub fn copy(d: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == d@,
{
    let mut r: Vec<u8> = Vec::with_capacity(d.len());
    r.extend_from_slice(d.as_slice());
    assert(r@ =~= d@);
    r
}

} // verus!
