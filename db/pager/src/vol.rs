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
    m.some_image() && forall|f: Image| #[trigger] m.crash_image(f) ==> redo(pages_of(f), rs) == s
}

pub open spec fn log_gives(m: Media, a: Records, b: Records) -> bool {
    m.some_image() && forall|l: Image| #[trigger] m.crash_image(l) ==> wal_yields(l, a, b)
}

/// A crash at any moment has an outcome.
pub proof fn lemma_possible(m: Moment)
    requires
        m.log.some_image(),
        m.file.some_image(),
    ensures
        possible(outcomes(m)),
{
    let l = choose|l: Image| #[trigger] m.log.crash_image(l);
    let f = choose|f: Image| #[trigger] m.file.crash_image(f);
    if wal_good(l) {
        let rs = lemma_good_recovers(l);
        let s = redo(pages_of(f), rs);
        assert(rec(l, f, Some(s)));
        assert(outcomes(m).contains(Some(s)));
    } else {
        assert(rec(l, f, None));
        assert(outcomes(m).contains(None));
    }
}

proof fn lemma_moment(m: Moment, a: Records, b: Records, s: Pgs, t: Pgs)
    requires
        log_gives(m.log, a, b),
        file_gives(m.file, a, s),
        file_gives(m.file, b, t),
    ensures
        possible(outcomes(m)),
        forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> r == Some(s) || r == Some(t),
{
    lemma_possible(m);
}

/// Pages the log does not cover are settled, so any image of the file will do.
proof fn lemma_file_gives(m: Media, v: PagesView, skip: int, rs: Records)
    requires
        m.some_image(),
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
        since(a, b)[j].some_image(),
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
    assert forall|k: int| h0.len() <= k < h1.len() implies possible(#[trigger] h1[k]) && forall|r: Option<Pgs>| #[trigger]
        h1[k].contains(r) ==> r == Some(s) || r == Some(t) by {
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
        assert(h1[k] == outcomes(m));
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
    assert forall|k: int| h0.len() <= k < h1.len() implies possible(#[trigger] h1[k]) && forall|r: Option<Pgs>| #[trigger]
        h1[k].contains(r) ==> r == Some(s) by {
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
        assert(h1[k] == outcomes(m));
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

/// What a crash at `m` leads to, one at `m0` could; and it leads somewhere.
pub open spec fn no_new(m: Moment, m0: Moment) -> bool {
    possible(outcomes(m)) && forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) ==> after_crash(m0, r)
}

/// No state in `past` is worse than `m0`.
pub open spec fn none_worse(past: Seq<Moment>, m0: Moment) -> bool {
    forall|k: int| 0 <= k < past.len() ==> no_new(#[trigger] past[k], m0)
}

/// A state `open` puts the devices in, whether it succeeds or not.
proof fn lemma_open_moment(m0: Moment, m: Moment)
    requires
        m0.log.wf(),
        !after_crash(m0, None),
        m.log.some_image(),
        m.file.some_image(),
        forall|l: Image| #[trigger] m.log.crash_image(l) ==> wal_reopens(m0.log)(l),
        forall|f: Image| #[trigger] m.file.crash_image(f) ==> m0.file.crash_image(f),
    ensures
        no_new(m, m0),
{
    lemma_possible(m);
    lemma_cur_image(m0.log);
    assert forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) implies after_crash(m0, r) by {
        let (l, f) = choose|l: Image, f: Image| #[trigger] m.log.crash_image(l) && #[trigger] m.file.crash_image(f) && rec(l, f, r);
        assert(m0.file.crash_image(f));
        if m0.log.crash_image(l) {
            assert(rec(l, f, r));
        } else {
            assert(wal_reopens(m0.log)(l));
            assert(wal_good(l));
            let rs = choose|rs: Records| #[trigger] recovers(l, rs) && r->0 == redo(pages_of(f), rs);
            assert(recovers(m0.log.cur, rs));
            assert(rec(m0.log.cur, f, r));
        }
    }
}

/// What holds of the states a device passed through holds of the one it is in.
proof fn lemma_since(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool, j: int)
    requires
        steps(a, b, p),
        a.media.wf(),
        forall|img: Image| #[trigger] a.media.crash_image(img) ==> p(img),
        0 <= j < since(a, b).len(),
    ensures
        since(a, b)[j].some_image(),
        forall|img: Image| #[trigger] since(a, b)[j].crash_image(img) ==> p(img),
{
    lemma_media(a, b, p);
    if j < b.trace.len() - a.trace.len() {
        lemma_step_media(a, b, p, j);
    }
}

proof fn lemma_media(a: DiskState, b: DiskState, p: spec_fn(Image) -> bool)
    requires
        steps(a, b, p),
        a.media.wf(),
        forall|img: Image| #[trigger] a.media.crash_image(img) ==> p(img),
    ensures
        b.media.some_image(),
        forall|img: Image| #[trigger] b.media.crash_image(img) ==> p(img),
{
    lemma_cur_image(a.media);
    if b.trace.len() > a.trace.len() {
        assert(b.media == b.trace[b.trace.len() - 1]);
        assert(b.trace[b.trace.len() - 1].some_image());
    }
}

/// All states of `open`, whether it succeeds or not.
proof fn lemma_open_past(l0: DiskState, l1: DiskState, f0: DiskState, f1: DiskState)
    requires
        l0.media.wf(),
        f0.media.wf(),
        !after_crash(Moment { log: l0.media, file: f0.media }, None),
        steps(l0, l1, wal_reopens(l0.media)),
        steps(f0, f1, |img: Image| f0.media.crash_image(img)),
    ensures
        none_worse(open_past(l0, l1, f0, f1), Moment { log: l0.media, file: f0.media }),
{
    let m0 = Moment { log: l0.media, file: f0.media };
    let (p, q) = (wal_reopens(l0.media), |img: Image| f0.media.crash_image(img));
    let a = log_moved(seq![m0], l0, l1, f0.media);
    let past = open_past(l0, l1, f0, f1);
    lemma_cur_image(l0.media);
    lemma_cur_image(f0.media);
    lemma_media(l0, l1, p);
    assert forall|k: int| 0 <= k < past.len() implies no_new(#[trigger] past[k], m0) by {
        let m = past[k];
        if k == 0 {
            assert(m == m0);
        } else if k < a.len() {
            lemma_since(l0, l1, p, k - 1);
            assert(m == Moment { log: since(l0, l1)[k - 1], file: m0.file });
        } else {
            lemma_since(f0, f1, q, k - a.len());
            assert(m == Moment { log: l1.media, file: since(f0, f1)[k - a.len()] });
            assert forall|f: Image| #[trigger] m.file.crash_image(f) implies m0.file.crash_image(f) by {
                assert(q(f));
            }
        }
        lemma_open_moment(m0, m);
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

    /// The log's device and the pages'.
    pub closed spec fn disks(&self) -> (DiskState, DiskState) {
        (self.duo.log().disk(), self.duo.file().disk())
    }

    /// Gives the devices back.
    pub fn close(self) -> (r: (L, P, Ghost<Seq<Moment>>))
        ensures
            (r.0@, r.1@) == self.disks(),
            r.2@ == self.past(),
    {
        self.duo.close()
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
        let r = choose|r: Option<Pgs>| #[trigger] outcomes(self.duo.now()).contains(r);
        assert(r == Some(self.pgs()));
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

    /// Opens a volume as a crash left it, provided whatever that crash can leave is readable. What it finds is one of the
    /// outcomes the crash could have, and from here on is durable. A crash meanwhile, or after this failed, has no outcome
    /// the first could not.
    pub fn open(log: L, file: P) -> (r: Result<Self, NotOpened<L, P>>)
        requires
            log@.ready(),
            file@.ready(),
            !after_crash(Moment { log: log@.media, file: file@.media }, None),
        ensures
            r matches Ok(v) ==> {
                let m = Moment { log: log@.media, file: file@.media };
                &&& v.inv()
                &&& !v.dead()
                &&& v.pgs().len() == file@.blocks()
                &&& after_crash(m, Some(v.pgs()))
                &&& v.past() == open_past(log@, v.disks().0, file@, v.disks().1)
                &&& none_worse(v.past(), m)
            },
            r matches Err(e) ==> e.past@ == open_past(log@, e.log@, file@, e.file@) && none_worse(
                e.past@,
                Moment { log: log@.media, file: file@.media },
            ),
    {
        let (n, m) = (file.blocks(), log.blocks());
        let ghost (l0, f0) = (log@, file@);
        let ghost m0 = Moment { log: l0.media, file: f0.media };
        if m == 0 || n > usize::MAX as u64 {
            proof {
                lemma_steps_refl(l0, wal_reopens(l0.media));
                lemma_steps_refl(f0, |img: Image| f0.media.crash_image(img));
                lemma_open_past(l0, l0, f0, f0);
            }
            let ghost past = open_past(l0, l0, f0, f0);
            return Err(NotOpened { err: DbError::Full, log, file, past: Ghost(past) });
        }
        proof {
            lemma_now(m0, None);
        }
        let (duo, recs) = match Duo::open(log, file) {
            Ok(x) => x,
            Err(e) => {
                proof {
                    lemma_open_past(l0, e.log@, f0, e.file@);
                }
                return Err(e);
            },
        };
        let over = replay(nones(n as usize), recs);
        let v = Vol { duo, over, cap: m - 1 };
        proof {
            assert(pages_of(f0.media.cur) =~= duo.file()@.pages);
            lemma_now(m0, Some(v.pgs()));
            lemma_open_past(l0, duo.log().disk(), f0, duo.file().disk());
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
            r is Ok ==> !final(self).dead() && final(self).pgs() == put_all(old(self).pgs(), ws@),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead()
                ||| e is TooBig && *final(self) == *old(self)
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
