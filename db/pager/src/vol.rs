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
use db_disk::log::chunks_len;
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

/// Recovery of `img` may yield `r`; `None`: it is not a database file.
pub open spec fn rec(img: Image, r: Option<Pgs>) -> bool {
    match r {
        None => !exists|n: u64| #[trigger] laid(img, n) && wal_good(log_of(n, img)),
        Some(s) => exists|n: u64, rs: Records| #[trigger]
            laid(img, n) && #[trigger] recovers(log_of(n, img), rs) && s == redo(pages_of(file_of(n, img)), rs),
    }
}

/// After a crash at `m` recovery may yield `r`.
pub open spec fn after_crash(m: Media, r: Option<Pgs>) -> bool {
    exists|img: Image| #[trigger] m.crash_image(img) && rec(img, r)
}

pub open spec fn outcomes(m: Media) -> ISet<Option<Pgs>> {
    ISet::new(|r: Option<Pgs>| after_crash(m, r))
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
        let s = redo(pages_of(file_of(n, img)), rs);
        assert(rec(img, Some(s)));
        assert(outcomes(m).contains(Some(s)));
    } else {
        assert(rec(img, None));
        assert(outcomes(m).contains(None));
    }
}

/// `open` failed; the device comes back, with every state it was in.
pub struct NotOpened<D> {
    pub why: DbError,
    pub dev: D,
}

/// What a crash at `m` leads to, one at `m0` could; and it leads somewhere.
pub open spec fn no_new(m0: Media, m: Media) -> bool {
    possible(outcomes(m)) && forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> after_crash(m0, r)
}

/// `b` is the device `a` after some calls, and in every state it entered meanwhile a crash leads nowhere one at `a` could not.
pub open spec fn unhurt(a: DiskState, b: DiskState) -> bool {
    forall|k: int| a.trace.len() <= k < b.trace.len() ==> no_new(a.media, #[trigger] b.trace[k])
}

/// There is a database file as `img` is, though perhaps with damaged pages.
pub open spec fn readable(img: Image) -> bool {
    !rec(img, None)
}

/// A device whose every crash outcome can be read can be read as it is.
pub proof fn lemma_readable(m: Media)
    requires
        m.wf(),
        !after_crash(m, None),
    ensures
        readable(m.cur),
{
    lemma_cur_image(m);
}

/// `img` is laid out with a log too short for a batch of one page.
pub open spec fn cramped(img: Image) -> bool {
    exists|n: u64| #[trigger] laid(img, n) && n < 3
}

/// What a crash leads to from each state of a device.
pub open spec fn hist_of(trace: Seq<Media>) -> History<Pgs> {
    trace.map_values(|m: Media| outcomes(m))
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

/// A page the log says nothing about is settled in the file.
pub open spec fn covers(v: PagesView, rs: Records) -> bool {
    &&& v.settled.len() == v.pages.len()
    &&& forall|b: int| 0 <= b < v.pages.len() && #[trigger] top(rs, b) is None ==> v.settled[b]
}

/// Pages the log does not cover are settled, so any image of the file will do.
proof fn lemma_file_gives(f: Image, v: PagesView, skip: int, rs: Records)
    requires
        keeps(v, skip, f),
        covers(v, rs),
        0 <= skip < v.pages.len() ==> top(rs, skip) is Some,
    ensures
        redo(pages_of(f), rs) == redo(v.pages, rs),
{
    assert forall|b: int| 0 <= b < v.pages.len() && top(rs, b) is None implies #[trigger] pages_of(f)[b] == v.pages[b] by {
        assert(v.settled[b]);
        assert(page_of(f[b]) == v.pages[b]);
    }
    lemma_redo_covered(v.pages, pages_of(f), rs);
}

/// From the images a call of `duo` can leave, recovery yields the pages under the one log or under the other.
proof fn lemma_gives(img: Image, n: u64, a: Records, b: Records, v: PagesView, skip: int)
    requires
        both(n, a, b, v, skip)(img),
        covers(v, a),
        covers(v, b),
        0 <= skip < v.pages.len() ==> top(a, skip) is Some && top(b, skip) is Some,
    ensures
        forall|r: Option<Pgs>| #[trigger] rec(img, r) ==> r == Some(redo(v.pages, a)) || r == Some(redo(v.pages, b)),
{
    lemma_file_gives(file_of(n, img), v, skip, a);
    lemma_file_gives(file_of(n, img), v, skip, b);
    assert forall|r: Option<Pgs>| #[trigger] rec(img, r) implies r == Some(redo(v.pages, a)) || r == Some(redo(v.pages, b)) by {
        if r is Some {
            let (m, rs) = choose|m: u64, rs: Records| #[trigger]
                laid(img, m) && #[trigger] recovers(log_of(m, img), rs) && r->0 == redo(pages_of(file_of(m, img)), rs);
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
        0 <= skip < v.pages.len() ==> top(a, skip) is Some && top(b, skip) is Some,
    ensures
        atomic(hist_of(d0.trace), hist_of(d1.trace), redo(v.pages, a), redo(v.pages, b)),
        steps(d0, d1, any()),
{
    let (h0, h1) = (hist_of(d0.trace), hist_of(d1.trace));
    let p = both(n, a, b, v, skip);
    lemma_steps_weaken(d0, d1, p, any());
    assert forall|k: int| 0 <= k < h0.len() implies #[trigger] h1[k] == h0[k] by {
        assert(d1.trace.take(d0.trace.len() as int)[k] == d1.trace[k]);
    }
    assert forall|k: int| h0.len() <= k < h1.len() implies possible(#[trigger] h1[k]) by {
        lemma_possible(d1.trace[k]);
    }
    assert forall|k: int, r: Option<Pgs>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(
        redo(v.pages, a),
    ) || r == Some(redo(v.pages, b)) by {
        let m = d1.trace[k];
        assert(after_crash(m, r));
        let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
        assert(p(img));
        lemma_gives(img, n, a, b, v, skip);
    }
}

/// While a file is opened a crash leads nowhere it could not lead before.
proof fn lemma_opened(d0: DiskState, d1: DiskState, n: u64)
    requires
        d0.media.wf(),
        steps(d0, d1, opens(d0.media, n)),
        laid(d0.media.cur, n),
        wal_good(log_of(n, d0.media.cur)),
    ensures
        unhurt(d0, d1),
{
    let cur = d0.media.cur;
    lemma_cur_image(d0.media);
    assert forall|k: int, r: Option<Pgs>|
        d0.trace.len() <= k < d1.trace.len() && #[trigger] outcomes(#[trigger] d1.trace[k]).contains(r) implies after_crash(d0.media, r) by {
        let m = d1.trace[k];
        assert(after_crash(m, r));
        let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
        assert(opens(d0.media, n)(img));
        if !d0.media.crash_image(img) {
            assert(r is Some);
            let (o, rs) = choose|o: u64, rs: Records| #[trigger]
                laid(img, o) && #[trigger] recovers(log_of(o, img), rs) && r->0 == redo(pages_of(file_of(o, img)), rs);
            lemma_laid(img, n, o);
            assert(recovers(log_of(n, cur), rs));
            assert(rec(cur, r));
        }
    }
    assert forall|k: int| d0.trace.len() <= k < d1.trace.len() implies no_new(d0.media, #[trigger] d1.trace[k]) by {
        lemma_possible(d1.trace[k]);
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

    /// The device may fail. The same over a volume's whole life.
    pub closed spec fn faulty(&self) -> bool {
        self.duo.faulty()
    }

    /// Blocks the empty log has room for. The same over a volume's whole life.
    pub closed spec fn cap(&self) -> nat {
        self.cap as nat
    }

    /// How full the log is.
    pub closed spec fn log_use(&self) -> LogUse {
        LogUse { cap: self.cap as nat, free: self.duo.log().room(), bytes: encode(self.duo.log()@.buffered).len() }
    }

    /// Nothing waits when the bytes are none, and what waits fits.
    proof fn lemma_use(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.idle() <==> self.log_use().bytes == 0,
            self.log_use().blocks() <= self.log_use().free <= self.cap,
    {
        self.duo.lemma_size();
    }

    /// The committed pages.
    pub closed spec fn pgs(&self) -> Pgs {
        redo(self.duo.file().pages, self.recs())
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
    {
        self.duo.lemma_quiet();
    }

    pub open spec fn hist(&self) -> History<Pgs> {
        hist_of(self.dev().trace)
    }

    pub proof fn lemma_durable(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            durable(self.hist(), self.safe()),
    {
        self.duo.lemma_quiet();
        let (n, rs, v) = (self.duo.n(), self.duo.log()@.synced, self.duo.file());
        assert(self.hist().last() == outcomes(self.dev().media));
        assert forall|r: Option<Pgs>| #[trigger] self.hist().last().contains(r) implies r == Some(self.safe()) by {
            assert(after_crash(self.dev().media, r));
            let img = choose|img: Image| #[trigger] self.dev().media.crash_image(img) && rec(img, r);
            assert(both(n, rs, rs, v, -1)(img));
            lemma_gives(img, n, rs, rs, v, -1);
        }
        lemma_possible(self.dev().media);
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
                &&& v.faulty() == dev@.faulty
                &&& v.pgs().len() == dev@.blocks() - 1 - log
                &&& v.cap() == log - 1 >= 4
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

    /// Opens a volume, whatever is on the device. What it finds is durable from here on. If the device as it is can be read,
    /// what it finds is one of the outcomes the last crash could have, and a crash meanwhile, or after this failed, has no
    /// outcome that one could not. Without that, it is still what the device says, unless it fails.
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.idle()
                &&& v.faulty() == dev@.faulty
                &&& steps(dev@, v.dev(), any())
                &&& !dev@.faulty || readable(dev@.media.cur) ==> {
                    &&& after_crash(dev@.media, Some(v.pgs()))
                    &&& v.cap() < 2 ==> cramped(dev@.media.cur)
                }
                &&& readable(dev@.media.cur) ==> unhurt(dev@, v.dev())
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& readable(dev@.media.cur) ==> unhurt(dev@, e.dev@)
                &&& dev@.faulty || !readable(dev@.media.cur) || dev@.blocks() > usize::MAX
            },
    {
        let blocks = dev.blocks();
        let ghost d0 = dev@;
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
                    if readable(d0.media.cur) {
                        let n = choose|n: u64| #[trigger] laid(d0.media.cur, n) && wal_good(log_of(n, d0.media.cur));
                        assert(laid(d0.media.cur, n));
                        lemma_opened(d0, dev@, n);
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
            v.lemma_open(d0);
        }
        Ok(v)
    }

    /// What `open` found, against the device `d0` as it was.
    proof fn lemma_open(&self, d0: DiskState)
        requires
            d0.media.wf(),
            self.inv(),
            self.idle(),
            self.duo.file().pages == pages_of(file_of(self.duo.n(), d0.media.cur)),
            !d0.faulty ==> laid(d0.media.cur, self.duo.n()) && recovers(log_of(self.duo.n(), d0.media.cur), self.duo.log()@.synced),
            forall|n: u64| #[trigger]
                laid(d0.media.cur, n) ==> self.duo.n() == n && (wal_good(log_of(n, d0.media.cur)) ==> recovers(
                    log_of(n, d0.media.cur),
                    self.duo.log()@.synced,
                ) && steps(d0, self.dev(), opens(d0.media, n))),
        ensures
            !d0.faulty || readable(d0.media.cur) ==> {
                &&& after_crash(d0.media, Some(self.pgs()))
                &&& self.cap() < 2 ==> cramped(d0.media.cur)
            },
            readable(d0.media.cur) ==> unhurt(d0, self.dev()),
    {
        let cur = d0.media.cur;
        self.lemma_idle();
        lemma_cur_image(d0.media);
        let n = self.duo.n();
        if readable(cur) {
            let m = choose|m: u64| #[trigger] laid(cur, m) && wal_good(log_of(m, cur));
            assert(laid(cur, m));
            lemma_opened(d0, self.dev(), n);
        }
        if readable(cur) || !d0.faulty {
            assert(laid(cur, n) && recovers(log_of(n, cur), self.duo.log()@.synced));
            assert(rec(cur, Some(self.pgs())));
        }
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        ensures
            r@ == self.dev(),
    {
        self.duo.into_dev()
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
            self.pgs()[p as int] is None && r is Ok ==> self.faulty(),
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

    /// Copies the log's pages into the file, then empties the log.
    fn checkpoint(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
        ensures
            final(self).inv(),
            r is Ok ==> final(self).idle(),
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= old(self).cap() + 3,
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).duo.log().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        self.write_back()?;
        let ghost o = *self;
        let r = self.empty();
        proof {
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), o.pgs());
            lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
        }
        r
    }

    /// Copies the log's pages into the file, each once.
    fn write_back(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
        ensures
            final(self).inv(),
            r is Ok ==> final(self).idle(),
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= old(self).cap(),
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).duo.file().pages == final(self).pgs(),
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        let ghost s = self.pgs();
        let ghost rs = self.duo.log()@.synced;
        let ks = self.over.keys();
        let ghost n = self.duo.count();
        let mut i: usize = 0;
        proof {
            lemma_steps_refl(self.dev(), any());
            self.lemma_held();
            self.duo.lemma_quiet();
            assert(self.recs() =~= rs);
        }
        while i < ks.len()
            invariant
                i <= ks@.len() <= self.cap,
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
                atomic(old(self).hist(), self.hist(), s, s),
                steps(old(self).dev(), self.dev(), any()),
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
                    lemma_step(o.dev(), self.dev(), o.duo.n(), rs, rs, v, p as int);
                    lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
                    if r is Ok {
                        let w = self.duo.file();
                        assert forall|b: int| 0 <= b < w.pages.len() && #[trigger] top(rs, b) is None implies w.settled[b] by {
                            assert(v.settled[b]);
                        }
                        assert(self.pgs() =~= s);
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
            assert(o.duo.file().pages =~= s);
        }
        Ok(())
    }

    /// Empties the log, once the file holds what it says.
    fn empty(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
            old(self).duo.file().pages =~= old(self).pgs(),
        ensures
            final(self).inv(),
            r is Ok ==> final(self).idle(),
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            calls(old(self).dev(), final(self).dev()) <= 3,
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).duo.log().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        let ghost s = self.pgs();
        let ghost rs = self.duo.log()@.synced;
        proof {
            assert(self.recs() =~= rs);
            lemma_steps_refl(self.dev(), any());
        }
        let ghost o = *self;
        proof {
            o.duo.lemma_quiet();
        }
        let r = self.duo.flush();
        proof {
            self.duo.lemma_quiet();
            lemma_step(o.dev(), self.dev(), o.duo.n(), rs, rs, o.duo.file(), -1);
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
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
            lemma_step(o.dev(), self.dev(), o.duo.n(), Seq::empty(), rs, o.duo.file(), -1);
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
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

    /// Makes the first `n` pages known: each was read and holds what was read. A page file this database did not write can
    /// have a block with a wrong checksum that damage in the read then makes look right; a later read could give something
    /// else. So whatever is taken from the page file is written back, through the log, as recovery does with the log's own blocks.
    /// It changes nothing when the first `n` pages were all stored.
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
                &&& !old(self).faulty() ==> final(self).pgs() == old(self).pgs()
            },
            some_to(old(self).pgs(), n as int) ==> {
                &&& atomic(old(self).hist(), final(self).hist(), old(self).pgs(), old(self).pgs())
                &&& r is Ok ==> final(self).pgs() == old(self).pgs()
            },
            r is Err ==> old(self).faulty() || !some_to(old(self).pgs(), n as int) || old(self).cap() < 2,
    {
        let ghost s = self.pgs();
        let ghost all = some_to(s, n as int);
        let ghost same = all || !self.faulty();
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
                all == some_to(s, n as int),
                same == (all || !old(self).faulty()),
                self.pgs().len() == s.len(),
                self.faulty() == old(self).faulty(),
                self.cap() == old(self).cap(),
                steps(old(self).dev(), self.dev(), any()),
                most > 0 ==> self.takes(most as nat),
                self.cap() >= 2 ==> most > 0,
                same ==> self.pgs() == s,
                all ==> atomic(old(self).hist(), self.hist(), s, s),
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
                    all == some_to(s, n as int),
                    same == (all || !old(self).faulty()),
                    self.pgs().len() == s.len(),
                    self.faulty() == old(self).faulty(),
                    self.cap() == old(self).cap(),
                    steps(old(self).dev(), self.dev(), any()),
                    all ==> atomic(old(self).hist(), self.hist(), s, s),
                    same ==> self.pgs() == s,
                    ws@.len() <= most,
                    stored_to(self.pgs(), b0 as int),
                    fills(s, self.pgs()),
                    forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < b && ws@[j].1@.len() == PAGE && (same
                        ==> self.pgs()[ws@[j].0 as int] is Some) && (self.pgs()[ws@[j].0 as int] matches Some(x) ==> x == ws@[j].1@),
                    forall|c: int| 0 <= c < b ==> (#[trigger] self.pgs()[c] matches Some(d) && d.len() == PAGE) || last_write(ws@, c) is Some,
                decreases n - b,
            {
                proof {
                    self.duo.lemma_quiet();
                }
                if self.over.get(b as u64).is_none() {
                    let d = self.read(b as u64)?;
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
                    assert forall|c: int| 0 <= c < s.len() && #[trigger] last_write(w, c) is Some implies last_write(w, c)->0.len() == PAGE && (same
                        ==> o.pgs()[c] is Some) && (o.pgs()[c] matches Some(x) ==> x == last_write(w, c)->0) by {
                        lemma_last_write(w, c);
                    }
                    if same {
                        assert(put_all(o.pgs(), w) =~= o.pgs());
                    }
                }
                let r = self.commit(ws);
                proof {
                    lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
                    if all {
                        lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
                    }
                }
                r?;
            }
        }
        Ok(())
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
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), put_all(old(self).pgs(), ws@)),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            calls(old(self).dev(), final(self).dev()) <= old(self).log_use().add_calls(ws@.len()) + old(self).log_use().add(
                ws@.len(),
            ).sync_calls(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == put_all(old(self).pgs(), ws@),
            r is Ok ==> final(self).log_use() == old(self).log_use().add(ws@.len()).synced(),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
            },
    {
        let ghost s = self.pgs();
        let ghost t = put_all(s, ws@);
        proof {
            self.lemma_idle();
            self.lemma_use();
        }
        let r = self.append(ws);
        let ghost o = *self;
        proof {
            if r is Err {
                lemma_either(old(self).hist(), self.hist(), s, s, t);
            }
        }
        r?;
        let r = self.sync();
        proof {
            lemma_atomic_trans(old(self).hist(), o.hist(), self.hist(), s, s, t);
            lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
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
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            calls(old(self).dev(), final(self).dev()) <= old(self).log_use().add_calls(ws@.len()),
            r matches Ok(flushed) ==> {
                &&& !final(self).dead()
                &&& final(self).pgs() == put_all(old(self).pgs(), ws@)
                &&& final(self).log_use() == old(self).log_use().add(ws@.len())
                &&& flushed ==> final(self).safe() == old(self).pgs()
                &&& !flushed ==> final(self).safe() == old(self).safe() && final(self).dev() == old(self).dev()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
            },
    {
        proof {
            lemma_steps_refl(self.dev(), any());
            self.lemma_use();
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
                lemma_more(old(self).duo.log()@.buffered, rec@);
            }
            self.took(ws, Ghost(*old(self)), Ghost(rec@));
            return Ok(false);
        }
        proof {
            assert(self.duo.log()@.buffered == old(self).duo.log()@.buffered);
            assert(self.recs() == old(self).recs());
            assert(self.inv() && !self.dead() && self.pgs() == old(self).pgs() && self.safe() == old(self).safe());
        }
        self.append_anew(ws, rec)?;
        Ok(true)
    }

    /// `append` when the log has no room for the batch `ws`, whose record is `rec`.
    fn append_anew(&mut self, ws: Vec<(u64, Vec<u8>)>, rec: Vec<u8>) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).takes(ws@.len()),
            rec@.len() == ws@.len() * ENTRY,
            forall|b: int| #[trigger] rec_top(rec@, b) == last_write(ws@, b),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            calls(old(self).dev(), final(self).dev()) <= old(self).log_use().sync_calls() + old(self).cap() + 3,
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).pgs() == put_all(old(self).pgs(), ws@)
                &&& final(self).safe() == old(self).pgs()
                &&& final(self).log_use() == (LogUse { cap: old(self).cap(), free: old(self).cap() as int, bytes: (4 + ws@.len() * ENTRY) as nat })
            },
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    {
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
        Ok(())
    }

    /// Everything is durable and in the file, and the log empty.
    fn make_room(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).log_use().sync_calls() + old(self).cap + 3,
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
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
            lemma_atomic_trans(old(self).hist(), o.hist(), self.hist(), old(self).safe(), o.pgs(), o.pgs());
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
            old(self).duo.log().room() == o.duo.log().room(),
            forall|b: int| #[trigger] rec_top(rec, b) == last_write(ws@, b),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < o.pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            !final(self).dead(),
            final(self).dev() == o.dev(),
            final(self).cap == o.cap,
            final(self).log_use() == (LogUse { bytes: o.log_use().more(ws@.len()), ..o.log_use() }),
            final(self).safe() == o.safe(),
            final(self).pgs() == put_all(o.pgs(), ws@),
            final(self).pgs().len() == o.pgs().len(),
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
            assert(o.duo.log()@.buffered.push(rec).drop_last() =~= o.duo.log()@.buffered);
        }
        let ghost k = ws@.len();
        self.cache.forget(&ws, Ghost(self.clean()));
        keep(&mut self.over, ws, Ghost(self.duo.count()));
        proof {
            assert(encode(self.recs()).len() == encode(rs).len() + 4 + k * ENTRY);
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
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), old(self).pgs()),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).log_use().sync_calls(),
            r is Ok ==> final(self).log_use() == old(self).log_use().synced(),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs(),
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
            old(self).idle() ==> r is Ok && final(self).dev() == old(self).dev(),
    {
        proof {
            lemma_steps_refl(self.dev(), any());
            self.lemma_use();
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
            assert forall|x: int| 0 <= x < o.duo.count() && #[trigger] top(b, x) is None implies o.duo.file().settled[x] by {
                lemma_top_more(a, o.duo.log()@.buffered, x);
            }
            lemma_step(o.dev(), self.dev(), o.duo.n(), a, b, o.duo.file(), -1);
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

/// What the log has room for, in blocks but `bytes`: all of it, what is free, and what waits for a `sync`.
pub ghost struct LogUse {
    pub cap: nat,
    pub free: int,
    pub bytes: nat,
}

impl LogUse {
    /// Bytes waiting once a batch of `n` pages does too.
    pub open spec fn more(self, n: nat) -> nat {
        (self.bytes + 4 + n * ENTRY) as nat
    }

    pub open spec fn has_room(self, n: nat) -> bool {
        chunks_len(self.more(n)) <= self.free && self.more(n) + DATA <= usize::MAX
    }

    /// After a batch of `n` pages. So a checkpoint comes once in as many batches as fill the log.
    pub open spec fn add(self, n: nat) -> LogUse {
        if self.has_room(n) {
            LogUse { bytes: self.more(n), ..self }
        } else {
            LogUse { free: self.cap as int, bytes: (4 + n * ENTRY) as nat, ..self }
        }
    }

    pub open spec fn synced(self) -> LogUse {
        LogUse { free: self.free - self.blocks(), bytes: 0, ..self }
    }

    /// Blocks that what waits takes.
    pub open spec fn blocks(self) -> nat {
        if self.bytes == 0 {
            0
        } else {
            chunks_len(self.bytes)
        }
    }

    /// The most writes and flushes a `sync` makes: the blocks, and three to end them.
    pub open spec fn sync_calls(self) -> nat {
        if self.bytes == 0 {
            0
        } else {
            chunks_len(self.bytes) + 3
        }
    }

    /// The most writes and flushes a batch of `n` pages makes: none, but when there is no room for it a `sync` and a checkpoint,
    /// which writes each page in the log once.
    pub open spec fn add_calls(self, n: nat) -> nat {
        if self.has_room(n) {
            0
        } else {
            self.sync_calls() + self.cap + 3
        }
    }
}

/// What a record adds.
proof fn lemma_more(a: Records, r: Seq<u8>)
    ensures
        encode(a.push(r)).len() == encode(a).len() + 4 + r.len(),
{
    assert(a.push(r).drop_last() =~= a);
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

/// Fewer outcomes are fewer.
proof fn lemma_either(h0: History<Pgs>, h1: History<Pgs>, s: Pgs, a: Pgs, b: Pgs)
    requires
        atomic(h0, h1, s, a),
        a == s || a == b,
    ensures
        atomic(h0, h1, s, b),
{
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

/// A smaller batch makes no more calls.
pub proof fn lemma_add_calls(u: LogUse, n: nat, m: nat)
    requires
        n <= m,
    ensures
        u.add_calls(n) <= u.add_calls(m),
{
    let (a, b) = (u.more(n) as int, u.more(m) as int);
    assert(a <= b && (a + DATA - 1) / DATA as int <= (b + DATA - 1) / DATA as int) by (nonlinear_arith)
        requires
            a == u.bytes + 4 + n * ENTRY,
            b == u.bytes + 4 + m * ENTRY,
            n <= m,
            DATA == 4076,
            ENTRY == 4100,
    ;
}

/// Moments that recover `s`, then moments that recover `s` or `t`.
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
