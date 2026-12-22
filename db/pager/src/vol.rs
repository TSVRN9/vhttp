//! The volume: a fixed number of pages, updated many at a time, atomically also across a crash. A batch is one log record;
//! the page file is written only from the log (`checkpoint`), when the log is full.
use crate::duo::*;
use crate::redo::*;
use db_disk::crc::read_le32;
use db_disk::disk::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::log::chunks_len;
use db_disk::log::DATA;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

// --- recovery ---

pub open spec fn pages_of(img: Image) -> Pgs {
    Seq::new(img.len(), |b: int| page_of(img[b]))
}

/// Recovery of the pair of images may yield `r`; `None`: the log is unreadable.
pub open spec fn rec(log: Image, file: Image, r: Option<Pgs>) -> bool {
    match r {
        None => !wal_good(log),
        Some(s) => exists|rs: Records| #[trigger] recovers(log, rs) && s == redo(pages_of(file), rs),
    }
}

/// After a crash at `m` recovery may yield `r`.
pub open spec fn after_crash(m: Moment, r: Option<Pgs>) -> bool {
    exists|l: Image, f: Image| #[trigger] m.log.crash_image(l) && #[trigger] m.file.crash_image(f) && rec(l, f, r)
}

pub open spec fn outcomes(m: Moment) -> ISet<Option<Pgs>> {
    ISet::new(|r: Option<Pgs>| after_crash(m, r))
}

pub open spec fn hist_of(past: Seq<Moment>) -> History<Pgs> {
    past.map_values(|m: Moment| outcomes(m))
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

/// Whatever the crash leaves of the file at `m`, `rs` done over it gives `s`.
pub open spec fn file_gives(m: Media, rs: Records, s: Pgs) -> bool {
    forall|f: Image| #[trigger] m.crash_image(f) ==> redo(pages_of(f), rs) == s
}

pub open spec fn log_gives(m: Media, a: Records, b: Records) -> bool {
    forall|l: Image| #[trigger] m.crash_image(l) ==> wal_yields(l, a, b)
}

proof fn lemma_moment(m: Moment, a: Records, b: Records, s: Pgs, t: Pgs)
    requires
        log_gives(m.log, a, b),
        file_gives(m.file, a, s),
        file_gives(m.file, b, t),
    ensures
        forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> r == Some(s) || r == Some(t),
{
}

/// Pages the log does not cover are settled, so any image of the file will do.
proof fn lemma_file_gives(m: Media, v: PagesView, skip: int, rs: Records)
    requires
        forall|f: Image| #[trigger] m.crash_image(f) ==> keeps(v, skip, f),
        covers(v, rs),
        0 <= skip < v.pages.len() ==> top(rs, skip) is Some,
        v.settled.len() == v.pages.len(),
    ensures
        file_gives(m, rs, redo(v.pages, rs)),
{
    assert forall|f: Image| #[trigger] m.crash_image(f) implies redo(pages_of(f), rs) == redo(v.pages, rs) by {
        assert(keeps(v, skip, f));
        assert forall|b: int| 0 <= b < v.pages.len() && top(rs, b) is None implies #[trigger] pages_of(f)[b] == v.pages[b] by {
            assert(v.settled[b]);
            assert(page_of(f[b]) == v.pages[b]);
        }
        lemma_redo_covered(v.pages, pages_of(f), rs);
    }
}

/// A page the log says nothing about is settled in the file.
pub open spec fn covers(v: PagesView, rs: Records) -> bool {
    forall|b: int| 0 <= b < v.pages.len() && #[trigger] top(rs, b) is None ==> v.settled[b]
}

proof fn lemma_step_media(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool, j: int)
    requires
        steps(a, b, p),
        0 <= j < since(a, b).len(),
        j < b.trace.len() - a.trace.len(),
    ensures
        forall|img: Image| #[trigger] since(a, b)[j].crash_image(img) ==> p(img),
{
    assert(since(a, b)[j] == b.trace[a.trace.len() + j]);
}

/// The log went from `a` to `b` while the file rested.
proof fn lemma_log_moved(
    past: Seq<Moment>,
    d0: DiskState,
    d1: DiskState,
    file: Media,
    a: Records,
    b: Records,
    end: Records,
    s: Pgs,
    t: Pgs,
)
    requires
        steps(d0, d1, |img: Image| wal_yields(img, a, b)),
        !d1.dead ==> log_gives(d1.media, end, end) && (end == a || end == b),
        file_gives(file, a, s),
        file_gives(file, b, t),
    ensures
        atomic(hist_of(past), hist_of(log_moved(past, d0, d1, file)), s, t),
{
    let q = log_moved(past, d0, d1, file);
    let (h0, h1) = (hist_of(past), hist_of(q));
    assert forall|k: int, r: Option<Pgs>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(s) || r
        == Some(t) by {
        let j = k - past.len();
        let m = q[k];
        assert(m == Moment { log: since(d0, d1)[j], file });
        if j < d1.trace.len() - d0.trace.len() {
            lemma_step_media(d0, d1, |img: Image| wal_yields(img, a, b), j);
            assert(log_gives(m.log, a, b));
        } else {
            assert(m.log == d1.media);
            assert(log_gives(m.log, a, b));
        }
        lemma_moment(m, a, b, s, t);
        assert(outcomes(m).contains(r));
    }
}

/// The file moved while the log rested.
proof fn lemma_file_moved(past: Seq<Moment>, log: Media, d0: DiskState, d1: DiskState, v: PagesView, skip: int, w: PagesView, rs: Records, s: Pgs)
    requires
        steps(d0, d1, |img: Image| keeps(v, skip, img)),
        covers(v, rs),
        0 <= skip < v.pages.len() ==> top(rs, skip) is Some,
        v.settled.len() == v.pages.len(),
        redo(v.pages, rs) == s,
        !d1.dead ==> file_gives(d1.media, rs, s),
        log_gives(log, rs, rs),
    ensures
        atomic(hist_of(past), hist_of(file_moved(past, log, d0, d1)), s, s),
{
    let q = file_moved(past, log, d0, d1);
    let (h0, h1) = (hist_of(past), hist_of(q));
    assert forall|k: int, r: Option<Pgs>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(s) by {
        let j = k - past.len();
        let m = q[k];
        assert(m == Moment { log, file: since(d0, d1)[j] });
        if j < d1.trace.len() - d0.trace.len() {
            lemma_step_media(d0, d1, |img: Image| keeps(v, skip, img), j);
            lemma_file_gives(m.file, v, skip, rs);
        } else {
            assert(m.file == d1.media);
        }
        lemma_moment(m, rs, rs, s, s);
        assert(outcomes(m).contains(r));
    }
}

/// What recovery makes of the contents now, a crash now can lead to.
proof fn lemma_now(m: Moment, r: Option<Pgs>)
    requires
        m.log.wf(),
        m.file.wf(),
    ensures
        rec(m.log.cur, m.file.cur, r) ==> after_crash(m, r),
{
    lemma_cur_image(m.log);
    lemma_cur_image(m.file);
}

/// Devices whose every crash outcome can be read can be read as they are.
pub proof fn lemma_readable(m: Moment)
    requires
        m.log.wf(),
        m.file.wf(),
        !after_crash(m, None),
    ensures
        wal_good(m.log.cur),
{
    lemma_now(m, None);
}

/// Whatever crash image the log has at `m`, it can be read, and says nothing `base` does not say.
pub open spec fn log_says(m: Media, base: Image) -> bool {
    forall|l: Image| #[trigger] m.crash_image(l) ==> wal_good(l) && forall|rs: Records| #[trigger] recovers(l, rs) ==> recovers(base, rs)
}

/// What a crash at `m` leads to, one at `m0` could.
pub open spec fn no_new(m: Moment, m0: Moment) -> bool {
    forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> after_crash(m0, r)
}

/// The log's moments while it was opened.
proof fn lemma_open_log(m0: Moment, l0: DiskState, l1: DiskState)
    requires
        m0.log == l0.media,
        m0.file.wf(),
        l0.media.wf(),
        steps(l0, l1, wal_reopens(l0.media)),
        !l1.dead ==> log_says(l1.media, l0.media.cur),
        wal_good(l0.media.cur),
    ensures
        forall|j: int| 0 <= j < since(l0, l1).len() ==> #[trigger] no_new(Moment { log: since(l0, l1)[j], file: m0.file }, m0),
{
    lemma_cur_image(l0.media);
    assert forall|j: int| 0 <= j < since(l0, l1).len() implies #[trigger] no_new(
        Moment { log: since(l0, l1)[j], file: m0.file },
        m0,
    ) by {
        let m = Moment { log: since(l0, l1)[j], file: m0.file };
        if j < l1.trace.len() - l0.trace.len() {
            lemma_step_media(l0, l1, wal_reopens(l0.media), j);
        }
        assert forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) implies after_crash(m0, r) by {
            let (l, f) = choose|l: Image, f: Image| #[trigger] m.log.crash_image(l) && #[trigger] m.file.crash_image(f) && rec(l, f, r);
            if l0.media.crash_image(l) {
                assert(m0.log.crash_image(l) && m0.file.crash_image(f));
            } else {
                assert(wal_good(l));
                let rs = choose|rs: Records| #[trigger] recovers(l, rs) && r->0 == redo(pages_of(f), rs);
                assert(recovers(l0.media.cur, rs));
                assert(rec(l0.media.cur, f, r));
            }
        }
    }
}

/// All moments of `open`.
proof fn lemma_open_hist(m0: Moment, l0: DiskState, l1: DiskState, f0: DiskState, f1: DiskState, rs: Records, s: Pgs)
    requires
        m0 == (Moment { log: l0.media, file: f0.media }),
        l0.media.wf(),
        f0.media.wf(),
        !l1.dead,
        !f1.dead,
        forall|j: int| 0 <= j < since(l0, l1).len() ==> #[trigger] no_new(Moment { log: since(l0, l1)[j], file: m0.file }, m0),
        steps(f0, f1, |img: Image| f0.media.crash_image(img)),
        log_gives(l1.media, rs, rs),
        recovers(l0.media.cur, rs),
        file_gives(f1.media, rs, s),
        after_crash(m0, Some(s)),
    ensures
        ({
            let h = hist_of(file_moved(log_moved(seq![m0], l0, l1, f0.media), l1.media, f0, f1));
            forall|k: int, x: Option<Pgs>| 0 <= k < h.len() && #[trigger] h[k].contains(x) ==> after_crash(m0, x)
        }),
{
    let a = log_moved(seq![m0], l0, l1, f0.media);
    let q = file_moved(a, l1.media, f0, f1);
    let h = hist_of(q);
    assert forall|k: int, x: Option<Pgs>| 0 <= k < h.len() && #[trigger] h[k].contains(x) implies after_crash(m0, x) by {
        let m = q[k];
        assert(outcomes(m).contains(x));
        if k == 0 {
            assert(m == m0);
        } else if k < a.len() {
            assert(m == Moment { log: since(l0, l1)[k - 1], file: m0.file });
            assert(no_new(m, m0));
        } else {
            let j = k - a.len();
            assert(m == Moment { log: l1.media, file: since(f0, f1)[j] });
            if j < f1.trace.len() - f0.trace.len() {
                lemma_step_media(f0, f1, |img: Image| f0.media.crash_image(img), j);
                let (l, f) = choose|l: Image, f: Image| #[trigger] m.log.crash_image(l) && #[trigger] m.file.crash_image(f) && rec(l, f, x);
                assert(wal_yields(l, rs, rs));
                lemma_cur_image(l0.media);
                assert(f0.media.crash_image(f));
                assert(rec(l0.media.cur, f, x));
            } else {
                assert(m.file == f1.media);
                lemma_moment(m, rs, rs, s, s);
            }
        }
    }
}

pub open spec fn opt(o: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(d) => Some(d@),
        None => None,
    }
}

// --- the volume ---

/// Bytes of a batch's record, checked not to overflow: a batch of `n` pages is refused beyond this.
pub const MAX_BATCH: usize = 1_000_000;

pub struct Vol<L: Disk, P: Disk> {
    duo: Duo<L, P>,
    /// What the log's records leave on each page.
    over: Vec<Option<Vec<u8>>>,
    /// Blocks the empty log has room for.
    cap: u64,
}

impl<L: Disk, P: Disk> Vol<L, P> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.duo.inv()
        &&& self.cap + 1 == self.duo.log().disk().blocks()
        &&& self.over@.len() == self.duo.file()@.pages.len()
        &&& self.over@.len() <= u64::MAX
        &&& !self.dead() ==> self.ready()
    }

    pub closed spec fn ready(&self) -> bool {
        let rs = self.duo.log()@.synced;
        &&& self.duo.log()@.buffered.len() == 0
        &&& covers(self.duo.file()@, rs)
        &&& forall|b: int| 0 <= b < self.over@.len() ==> opt(#[trigger] self.over@[b]) == top(rs, b)
        &&& forall|b: int| 0 <= b < self.over@.len() ==> (#[trigger] self.over@[b] matches Some(d) ==> d@.len() == PAGE)
    }

    pub closed spec fn dead(&self) -> bool {
        self.duo.dead()
    }

    /// One of the devices may fail. The same over a volume's whole life.
    pub closed spec fn faulty(&self) -> bool {
        self.duo.faulty()
    }

    /// Blocks the empty log has room for. The same over a volume's whole life.
    pub closed spec fn cap(&self) -> nat {
        self.cap as nat
    }

    /// The committed pages.
    pub closed spec fn pgs(&self) -> Pgs {
        redo(self.duo.file()@.pages, self.duo.log()@.synced)
    }

    pub closed spec fn past(&self) -> Seq<Moment> {
        self.duo.past()
    }

    /// What the two devices are now.
    pub closed spec fn devices(&self) -> Moment {
        self.duo.now()
    }

    pub proof fn lemma_devices(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.past().len() > 0,
            self.past().last() == self.devices(),
    {
        self.duo.lemma_inv();
    }

    pub open spec fn hist(&self) -> History<Pgs> {
        hist_of(self.past())
    }

    proof fn lemma_quiet(&self)
        requires
            self.duo.inv(),
            !self.dead(),
            covers(self.duo.file()@, self.duo.log()@.synced),
        ensures
            log_gives(self.duo.now().log, self.duo.log()@.synced, self.duo.log()@.synced),
            file_gives(self.duo.now().file, self.duo.log()@.synced, self.pgs()),
    {
        self.duo.lemma_inv();
        self.duo.log().lemma_quiet();
        self.duo.file().lemma_quiet();
        lemma_file_gives(self.duo.now().file, self.duo.file()@, -1, self.duo.log()@.synced);
    }

    pub proof fn lemma_durable(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            durable(self.hist(), self.pgs()),
    {
        self.lemma_quiet();
        self.duo.lemma_inv();
        let rs = self.duo.log()@.synced;
        lemma_moment(self.duo.now(), rs, rs, self.pgs(), self.pgs());
        assert(self.hist().last() == outcomes(self.past().last()));
    }

    /// A new volume of `file`'s size in which nothing is stored. Nothing is promised about a crash before it returns.
    pub fn create(log: L, file: P) -> (r: Result<Self, DbError>)
        requires
            log@.ready(),
            file@.ready(),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.pgs().len() == file@.blocks()
                &&& v.faulty() == (log@.faulty || file@.faulty)
            },
    {
        let (n, m) = (file.blocks(), log.blocks());
        if m == 0 || n > usize::MAX as u64 {
            return Err(DbError::Full);
        }
        let duo = match Duo::create(log, file) {
            Ok(d) => d,
            Err(_) => return Err(DbError::Io),
        };
        Ok(Vol { duo, over: nones(n as usize), cap: m - 1 })
    }

    /// Opens a volume, whatever is on the devices. What it finds is durable from here on. If the log as it is can be read, what
    /// it finds is one of the outcomes the last crash could have, and a crash meanwhile has no outcome that one could
    /// not. Without that, it is still what the devices say, unless they fail.
    pub fn open(log: L, file: P) -> (r: Result<Self, DbError>)
        requires
            log@.ready(),
            file@.ready(),
        ensures
            r matches Ok(v) ==> {
                let m = Moment { log: log@.media, file: file@.media };
                &&& v.inv()
                &&& !v.dead()
                &&& v.pgs().len() == file@.blocks()
                &&& v.cap() + 1 == log@.blocks()
                &&& v.faulty() == (log@.faulty || file@.faulty)
                &&& !log@.faulty || wal_good(m.log.cur) ==> after_crash(m, Some(v.pgs()))
                &&& wal_good(m.log.cur) ==> forall|k: int, x: Option<Pgs>|
                    0 <= k < v.hist().len() && #[trigger] v.hist()[k].contains(x) ==> after_crash(m, x)
            },
            r is Err ==> log@.faulty || file@.faulty || !wal_good(log@.media.cur) || file@.blocks() > usize::MAX,
    {
        let (n, m) = (file.blocks(), log.blocks());
        if m == 0 || n > usize::MAX as u64 {
            return Err(DbError::Full);
        }
        let ghost (l0, f0) = (log@, file@);
        let ghost m0 = Moment { log: l0.media, file: f0.media };
        let (duo, recs) = match Duo::open(log, file) {
            Ok(x) => x,
            Err(WalError::Corrupt) => return Err(DbError::Corrupt),
            Err(_) => return Err(DbError::Io),
        };
        let over = replay(nones(n as usize), recs);
        let v = Vol { duo, over, cap: m - 1 };
        proof {
            let rs = duo.log()@.synced;
            v.lemma_quiet();
            assert(pages_of(f0.media.cur) =~= duo.file()@.pages);
            lemma_now(m0, Some(v.pgs()));
            if wal_good(l0.media.cur) {
                lemma_open_log(m0, l0, duo.log().disk());
                lemma_open_hist(m0, l0, duo.log().disk(), f0, duo.file().disk(), rs, v.pgs());
            }
        }
        Ok(v)
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            n == self.pgs().len(),
            n <= u64::MAX,
    {
        self.over.len()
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
        let n = self.over.len();
        assert(p < n);
        proof {
            assert(opt(self.over@[p as int]) == top(self.duo.log()@.synced, p as int));
        }
        if let Some(d) = &self.over[p as usize] {
            return Ok(copy(d));
        }
        match self.duo.read(p) {
            Ok(d) => Ok(d),
            Err(PageError::Io) => Err(DbError::Read),
            Err(PageError::Corrupt) => Err(DbError::Corrupt),
        }
    }

    /// Copies the log's pages into the file, then empties the log.
    fn checkpoint(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).inv(),
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), old(self).pgs()),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).duo.log().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        let ghost s = self.pgs();
        let ghost rs = self.duo.log()@.synced;
        let n = self.over.len();
        let mut p: usize = 0;
        while p < n
            invariant
                p <= n == self.over@.len(),
                self.inv(),
                !self.dead(),
                self.pgs() == s,
                s == old(self).pgs(),
                self.over@ == old(self).over@,
                self.cap == old(self).cap,
                self.faulty() == old(self).faulty(),
                self.duo.log()@.synced == rs,
                atomic(old(self).hist(), self.hist(), s, s),
                forall|b: int| 0 <= b < p ==> #[trigger] self.duo.file()@.pages[b] == s[b],
            decreases n - p,
        {
            if let Some(d) = &self.over[p] {
                let d = copy(d);
                let ghost o = *self;
                proof {
                    o.lemma_quiet();
                    assert(opt(o.over@[p as int]) == top(rs, p as int));
                }
                let r = self.duo.write(p as u64, d);
                proof {
                    let (v, w) = (o.duo.file()@, self.duo.file()@);
                    assert(w.pages.len() == v.pages.len());
                    if r is Ok {
                        assert(covers(w, rs)) by {
                            assert forall|b: int| 0 <= b < w.pages.len() && #[trigger] top(rs, b) is None implies w.settled[b] by {
                                assert(v.settled[b]);
                            }
                        }
                        assert(self.pgs() =~= s);
                        self.lemma_quiet();
                    }
                    lemma_file_moved(o.past(), o.duo.now().log, o.duo.file().disk(), self.duo.file().disk(), v, p as int, w, rs, s);
                    lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
                }
                if r.is_err() {
                    return Err(DbError::Io);
                }
            } else {
                proof {
                    assert(opt(self.over@[p as int]) == top(rs, p as int));
                }
            }
            p += 1;
        }
        let ghost o = *self;
        proof {
            o.lemma_quiet();
        }
        let r = self.duo.flush();
        proof {
            if r is Ok {
                assert(self.pgs() =~= s);
                self.lemma_quiet();
            }
            lemma_file_moved(o.past(), o.duo.now().log, o.duo.file().disk(), self.duo.file().disk(), o.duo.file()@, -1, self.duo.file()@, rs, s);
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        let ghost o = *self;
        proof {
            assert(o.duo.file()@.pages =~= s);
            self.duo.lemma_inv();
            self.duo.file().lemma_quiet();
            lemma_file_gives(self.duo.now().file, self.duo.file()@, -1, Seq::empty());
            assert(redo(s, Seq::empty()) =~= s);
        }
        let r = self.duo.reset();
        self.over = nones(n);
        proof {
            if r is Ok {
                assert(self.duo.log()@.synced =~= Seq::empty());
                self.lemma_quiet();
                assert(self.pgs() =~= s);
            }
            lemma_log_moved(o.past(), o.duo.log().disk(), self.duo.log().disk(), o.duo.now().file, Seq::empty(), rs, Seq::empty(), s, s);
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        Ok(())
    }

    /// The empty log has room for a batch of `n` pages.
    pub open spec fn takes(&self, n: nat) -> bool {
        n <= MAX_BATCH && (4 + n * ENTRY + DATA - 1) / DATA as int <= self.cap()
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
            n <= old(self).pgs().len(),
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r is Ok ==> {
                &&& !final(self).dead()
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
        let most = self.batch();
        let mut b: usize = 0;
        while b < n
            invariant
                b <= n <= s.len(),
                self.inv(),
                !self.dead(),
                s == old(self).pgs(),
                all == some_to(s, n as int),
                same == (all || !old(self).faulty()),
                self.pgs().len() == s.len(),
                self.faulty() == old(self).faulty(),
                self.cap() == old(self).cap(),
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
                    s == old(self).pgs(),
                    all == some_to(s, n as int),
                    same == (all || !old(self).faulty()),
                    self.pgs().len() == s.len(),
                    self.faulty() == old(self).faulty(),
                    self.cap() == old(self).cap(),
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
                if self.over[b].is_none() {
                    let d = self.read(b as u64)?;
                    let ghost w0 = ws@;
                    ws.push((b as u64, d));
                    proof {
                        assert(ws@.drop_last() =~= w0);
                    }
                } else {
                    assert(opt(self.over@[b as int]) == top(self.duo.log()@.synced, b as int));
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
                    if all {
                        lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
                    }
                }
                r?;
            }
        }
        Ok(())
    }

    /// Writes all of `ws` or none of it, also across a crash. A batch larger than the log is refused.
    pub fn commit(&mut self, ws: Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            atomic(old(self).hist(), final(self).hist(), old(self).pgs(), put_all(old(self).pgs(), ws@)),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            r is Ok ==> !final(self).dead() && final(self).pgs() == put_all(old(self).pgs(), ws@),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
            },
    {
        let ghost s = self.pgs();
        let ghost t = put_all(s, ws@);
        let n = ws.len();
        if n > MAX_BATCH || (4 + n as u64 * ENTRY as u64 + DATA as u64 - 1) / DATA as u64 > self.cap {
            return Err(DbError::TooBig);
        }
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
        let mut r = self.duo.append(rec.as_slice());
        if r.is_err() {
            proof {
                assert(self.duo.log()@.buffered == old(self).duo.log()@.buffered);
                assert(self.inv() && !self.dead() && self.pgs() == s);
            }
            self.checkpoint()?;
            r = self.duo.append(rec.as_slice());
            proof {
                assert(encode(Seq::<Seq<u8>>::empty()).len() == 0);
            }
        }
        let ghost o = *self;
        proof {
            let rs = o.duo.log()@.synced;
            assert(o.duo.log()@.buffered =~= seq![rec@]);
            assert(rs + o.duo.log()@.buffered =~= rs.push(rec@));
            assert forall|b: int| #[trigger] top(rs.push(rec@), b) == or(last_write(ws@, b), top(rs, b)) by {
                lemma_top_push(rs, rec@, b);
            }
            assert(redo(o.duo.file()@.pages, rs.push(rec@)) =~= t);
            o.duo.lemma_inv();
            o.duo.file().lemma_quiet();
            lemma_file_gives(o.duo.now().file, o.duo.file()@, -1, rs);
            lemma_file_gives(o.duo.now().file, o.duo.file()@, -1, rs.push(rec@));
        }
        let r = self.duo.sync();
        proof {
            let rs = o.duo.log()@.synced;
            if r is Ok {
                self.lemma_quiet();
            }
            lemma_log_moved(o.past(), o.duo.log().disk(), self.duo.log().disk(), o.duo.now().file, rs, rs.push(rec@), rs.push(rec@), s, t);
            lemma_atomic(old(self).hist(), o.hist(), self.hist(), s);
        }
        if r.is_err() {
            return Err(DbError::Io);
        }
        keep(&mut self.over, ws);
        Ok(())
    }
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
proof fn lemma_last_write(ws: Seq<(u64, Vec<u8>)>, b: int)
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

/// A smaller batch takes no more room.
proof fn lemma_takes(n: nat, m: nat)
    requires
        n <= m,
    ensures
        (4 + n * ENTRY + DATA - 1) / DATA as int <= (4 + m * ENTRY + DATA - 1) / DATA as int,
{
    assert((4 + n * ENTRY + DATA - 1) / DATA as int <= (4 + m * ENTRY + DATA - 1) / DATA as int) by (nonlinear_arith)
        requires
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

/// Does the records over, in order; an entry for a page the volume does not have is passed over.
fn replay(over: Vec<Option<Vec<u8>>>, recs: Vec<Vec<u8>>) -> (r: Vec<Option<Vec<u8>>>)
    requires
        forall|b: int| 0 <= b < over@.len() ==> #[trigger] over@[b] is None,
    ensures
        r@.len() == over@.len(),
        forall|b: int| 0 <= b < r@.len() ==> opt(#[trigger] r@[b]) == top(recs@.map_values(|x: Vec<u8>| x@), b),
        forall|b: int| 0 <= b < r@.len() ==> (#[trigger] r@[b] matches Some(d) ==> d@.len() == PAGE),
{
    let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
    let mut over = over;
    let n = over.len();
    let mut i: usize = 0;
    while i < recs.len()
        invariant
            i <= recs@.len(),
            rs == recs@.map_values(|x: Vec<u8>| x@),
            over@.len() == n,
            forall|b: int| 0 <= b < n ==> opt(#[trigger] over@[b]) == top(rs.take(i as int), b),
            forall|b: int| 0 <= b < n ==> (#[trigger] over@[b] matches Some(d) ==> d@.len() == PAGE),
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
                over@.len() == n,
                forall|b: int| 0 <= b < n ==> or(#[trigger] rec_top(r@.skip(j as int), b), opt(over@[b])) == or(rec_top(r@, b), top(was, b)),
                forall|b: int| 0 <= b < n ==> (#[trigger] over@[b] matches Some(d) ==> d@.len() == PAGE),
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
            }
            let id = lo as u64 + 0x1_0000_0000 * hi as u64;
            let ghost o = over@;
            if id < n as u64 {
                let mut d: Vec<u8> = Vec::with_capacity(PAGE);
                d.extend_from_slice(vstd::slice::slice_subrange(r.as_slice(), j + 8, j + ENTRY));
                proof {
                    assert(d@ =~= ent_page(e));
                }
                over.set(id as usize, Some(d));
            }
            j += ENTRY;
            proof {
                assert forall|b: int| 0 <= b < n implies or(#[trigger] rec_top(r@.skip(j as int), b), opt(over@[b])) == or(
                    rec_top(r@, b),
                    top(was, b),
                ) by {
                    assert(or(rec_top(e, b), opt(o[b])) == or(rec_top(r@, b), top(was, b)));
                }
            }
        }
        proof {
            assert(rs.take(i + 1).drop_last() =~= was);
            assert(rs.take(i + 1).last() == r@);
            assert forall|b: int| 0 <= b < n implies opt(#[trigger] over@[b]) == top(rs.take(i + 1), b) by {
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
fn keep(over: &mut Vec<Option<Vec<u8>>>, ws: Vec<(u64, Vec<u8>)>)
    requires
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(over)@.len() && ws@[j].1@.len() == PAGE,
        forall|b: int| 0 <= b < old(over)@.len() ==> (#[trigger] old(over)@[b] matches Some(d) ==> d@.len() == PAGE),
    ensures
        final(over)@.len() == old(over)@.len(),
        forall|b: int| 0 <= b < old(over)@.len() ==> opt(#[trigger] final(over)@[b]) == or(last_write(ws@, b), opt(old(over)@[b])),
        forall|b: int| 0 <= b < old(over)@.len() ==> (#[trigger] final(over)@[b] matches Some(d) ==> d@.len() == PAGE),
{
    let ghost w0 = ws@;
    let mut ws = ws;
    let n = ws.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == ws@.len() == w0.len(),
            over@.len() == old(over)@.len(),
            forall|j: int| i <= j < n ==> #[trigger] ws@[j] == w0[j],
            forall|j: int| 0 <= j < n ==> (#[trigger] w0[j]).0 < old(over)@.len() && w0[j].1@.len() == PAGE,
            forall|b: int| 0 <= b < over@.len() ==> opt(#[trigger] over@[b]) == or(last_write(w0.take(i as int), b), opt(old(over)@[b])),
            forall|b: int| 0 <= b < over@.len() ==> (#[trigger] over@[b] matches Some(d) ==> d@.len() == PAGE),
        decreases n - i,
    {
        let mut x: (u64, Vec<u8>) = (0, Vec::new());
        ws.set_and_swap(i, &mut x);
        proof {
            assert(x == w0[i as int]);
            assert(w0.take(i + 1).drop_last() =~= w0.take(i as int));
            assert(w0.take(i + 1).last() == w0[i as int]);
        }
        over.set(x.0 as usize, Some(x.1));
        i += 1;
    }
    proof {
        assert(w0.take(n as int) =~= w0);
    }
}

pub fn nones(n: usize) -> (r: Vec<Option<Vec<u8>>>)
    ensures
        r@.len() == n,
        forall|b: int| 0 <= b < n ==> #[trigger] r@[b] is None,
{
    let mut r: Vec<Option<Vec<u8>>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            r@.len() == i,
            forall|b: int| 0 <= b < i ==> #[trigger] r@[b] is None,
        decreases n - i,
    {
        r.push(None);
        i += 1;
    }
    r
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
