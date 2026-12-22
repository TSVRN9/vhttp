//! The log and the page file as one thing with one past. A crash strikes both files at one moment, so what must be right is
//! every pair of states the two were in together. This module alone touches the files: each call moves one of them, and
//! its `ensures` appends exactly the pairs passed through. Its fields are private, so no other code can add, drop or
//! reorder a moment.
use db_disk::disk::*;
#[allow(unused_imports)]
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use dbspec::seams::DbError;
use vstd::prelude::*;

verus! {

/// The states of the log file and of the page file at one time.
pub ghost struct Moment {
    pub log: Media,
    pub file: Media,
}

/// The states a device went through between `a` and `b`, and then, unless it failed, the one it is in.
pub open spec fn since(a: DiskState, b: DiskState) -> Seq<Media> {
    let went = b.trace.skip(a.trace.len() as int);
    if b.dead {
        went
    } else {
        went.push(b.media)
    }
}

pub open spec fn log_moved(past: Seq<Moment>, a: DiskState, b: DiskState, file: Media) -> Seq<Moment> {
    past + since(a, b).map_values(|m: Media| Moment { log: m, file })
}

pub open spec fn file_moved(past: Seq<Moment>, log: Media, a: DiskState, b: DiskState) -> Seq<Moment> {
    past + since(a, b).map_values(|m: Media| Moment { log, file: m })
}

/// The pairs of states `open` passes through when it takes the devices from `l0`, `f0` to `l1`, `f1`: first the log
/// moves, then the file.
pub open spec fn open_past(l0: DiskState, l1: DiskState, f0: DiskState, f1: DiskState) -> Seq<Moment> {
    file_moved(log_moved(seq![Moment { log: l0.media, file: f0.media }], l0, l1, f0.media), l1.media, f0, f1)
}

/// `open` did not succeed: why, the devices, and every pair of states they were in since they were handed over.
pub struct NotOpened<L: Disk, P: Disk> {
    pub err: DbError,
    pub log: L,
    pub file: P,
    pub past: Ghost<Seq<Moment>>,
}

pub struct Duo<L: Disk, P: Disk> {
    log: Wal<L>,
    file: PageStore<P>,
    past: Ghost<Seq<Moment>>,
}

impl<L: Disk, P: Disk> Duo<L, P> {
    pub closed spec fn log(&self) -> Wal<L> {
        self.log
    }

    pub closed spec fn file(&self) -> PageStore<P> {
        self.file
    }

    /// Every pair of states since the files were handed over, the present one last.
    pub closed spec fn past(&self) -> Seq<Moment> {
        self.past@
    }

    pub open spec fn now(&self) -> Moment {
        Moment { log: self.log().disk().media, file: self.file().disk().media }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.log.inv()
        &&& self.file.inv()
        &&& self.past@.len() > 0
        &&& !self.dead() ==> self.past@.last() == self.now()
    }

    pub open spec fn dead(&self) -> bool {
        self.log().disk().dead || self.file().disk().dead
    }

    pub proof fn lemma_inv(&self)
        requires
            self.inv(),
        ensures
            self.log().inv(),
            self.file().inv(),
            self.past().len() > 0,
            !self.dead() ==> self.past().last() == self.now(),
    {
    }

    /// Makes two devices an empty log and a page file. A crash before it returns can leave anything, so the past starts at
    /// the end of the call; create a database where nothing looks for it yet.
    pub fn create(log: L, file: P) -> (r: Result<Self, WalError>)
        requires
            log@.ready(),
            file@.ready(),
            0 < log@.blocks() <= u64::MAX,
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.log()@.synced.len() == 0
                &&& d.log()@.buffered.len() == 0
                &&& d.log().disk().blocks() == log@.blocks()
                &&& d.file()@.pages.len() == file@.blocks()
                &&& forall|p: int| 0 <= p < d.file()@.settled.len() ==> #[trigger] d.file()@.settled[p]
                &&& d.past() == seq![d.now()]
            },
    {
        let log = match Wal::create(log) {
            Ok(w) => w,
            Err(_) => return Err(WalError::Io),
        };
        let file = match PageStore::open(file) {
            Ok(f) => f,
            Err(_) => return Err(WalError::Io),
        };
        let ghost now = Moment { log: log.disk().media, file: file.disk().media };
        let r = Duo { log, file, past: Ghost(Seq::empty().push(now)) };
        proof {
            r.file.lemma_quiet();
        }
        Ok(r)
    }

    /// Opens both, the log first; also the records found in the log. The past starts at the devices as given.
    pub fn open(log: L, file: P) -> (r: Result<(Self, Vec<Vec<u8>>), NotOpened<L, P>>)
        requires
            log@.ready(),
            file@.ready(),
            log@.blocks() <= u64::MAX,
        ensures
            r matches Ok((d, recs)) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.log()@.synced == recs@.map_values(|x: Vec<u8>| x@)
                &&& d.log()@.buffered.len() == 0
                &&& d.log().disk().blocks() == log@.blocks()
                &&& d.file()@.pages == pages_view(file@.media).pages
                &&& forall|p: int| 0 <= p < d.file()@.settled.len() ==> #[trigger] d.file()@.settled[p]
                &&& d.past() == open_past(log@, d.log().disk(), file@, d.file().disk())
                &&& wal_good(log@.media.cur) ==> recovers(log@.media.cur, d.log()@.synced) && steps(
                    log@,
                    d.log().disk(),
                    wal_reopens(log@.media),
                )
                &&& steps(file@, d.file().disk(), |img: Image| file@.media.crash_image(img))
            },
            r matches Err(e) ==> {
                &&& e.past@ == open_past(log@, e.log@, file@, e.file@)
                &&& wal_good(log@.media.cur) ==> steps(log@, e.log@, wal_reopens(log@.media))
                &&& steps(file@, e.file@, |img: Image| file@.media.crash_image(img))
            },
    {
        let ghost (l0, f0) = (log@, file@);
        let ghost p = |img: Image| f0.media.crash_image(img);
        let (log, recs) = match Wal::open(log) {
            Ok(w) => w,
            Err((e, log)) => {
                proof {
                    lemma_steps_refl(f0, p);
                }
                let err = match e {
                    WalError::Corrupt => DbError::Corrupt,
                    _ => DbError::Io,
                };
                let ghost past = open_past(l0, log@, f0, file@);
                return Err(NotOpened { err, log, file, past: Ghost(past) });
            },
        };
        let file = match PageStore::open(file) {
            Ok(f) => f,
            Err((_, file)) => {
                let log = log.close();
                let ghost past = open_past(l0, log@, f0, file@);
                return Err(NotOpened { err: DbError::Io, log, file, past: Ghost(past) });
            },
        };
        let ghost past = open_past(l0, log.disk(), f0, file.disk());
        Ok((Duo { log, file, past: Ghost(past) }, recs))
    }

    /// Gives the devices back.
    pub fn close(self) -> (r: (L, P, Ghost<Seq<Moment>>))
        ensures
            r.0@ == self.log().disk(),
            r.1@ == self.file().disk(),
            r.2@ == self.past(),
    {
        (self.log.close(), self.file.close(), self.past)
    }

    pub fn len(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.file()@.pages.len(),
    {
        self.file.len()
    }

    pub fn read(&self, p: u64) -> (r: Result<Vec<u8>, PageError>)
        requires
            self.inv(),
            p < self.file()@.pages.len(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.file()@.pages[p as int] matches Some(x) ==> d@ == x),
    {
        self.file.read(p)
    }

    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).file() == old(self).file(),
            final(self).past() == old(self).past(),
            final(self).log().disk() == old(self).log().disk(),
            final(self).log().room() == old(self).log().room(),
            final(self).log()@.synced == old(self).log()@.synced,
            r is Ok ==> final(self).log()@.buffered == old(self).log()@.buffered.push(rec@),
            r is Err ==> final(self).log()@.buffered == old(self).log()@.buffered,
            r matches Err(e) ==> (e is Io && old(self).log().disk().dead) || (e is Full && !old(self).log().fits(rec@.len())),
    {
        self.log.append(rec)
    }

    pub fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).file() == old(self).file(),
            final(self).log().disk().dead == (r is Err),
            r is Ok ==> final(self).log()@.synced == old(self).log()@.synced + old(self).log()@.buffered,
            r is Ok ==> final(self).log()@.buffered.len() == 0,
            final(self).past() == log_moved(
                old(self).past(),
                old(self).log().disk(),
                final(self).log().disk(),
                old(self).now().file,
            ),
            steps(
                old(self).log().disk(),
                final(self).log().disk(),
                |img: Image| wal_yields(img, old(self).log()@.synced, old(self).log()@.synced + old(self).log()@.buffered),
            ),
    {
        let r = self.log.sync();
        self.past = Ghost(log_moved(self.past@, old(self).log.disk(), self.log.disk(), old(self).now().file));
        r
    }

    pub fn reset(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).file() == old(self).file(),
            final(self).log().disk().dead == (r is Err),
            final(self).log()@.buffered == old(self).log()@.buffered,
            r is Ok ==> final(self).log()@.synced.len() == 0,
            r is Ok ==> final(self).log().room() == old(self).log().disk().blocks() - 1,
            final(self).past() == log_moved(
                old(self).past(),
                old(self).log().disk(),
                final(self).log().disk(),
                old(self).now().file,
            ),
            steps(
                old(self).log().disk(),
                final(self).log().disk(),
                |img: Image| wal_yields(img, Seq::empty(), old(self).log()@.synced),
            ),
    {
        let r = self.log.reset();
        self.past = Ghost(log_moved(self.past@, old(self).log.disk(), self.log.disk(), old(self).now().file));
        r
    }

    pub fn write(&mut self, p: u64, d: Vec<u8>) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
            p < old(self).file()@.pages.len(),
            d@.len() == PAGE,
        ensures
            final(self).inv(),
            final(self).log() == old(self).log(),
            final(self).file().disk().dead == (r is Err),
            r is Ok ==> final(self).file()@.pages == old(self).file()@.pages.update(p as int, Some(d@)),
            r is Ok ==> forall|c: int| 0 <= c < old(self).file()@.pages.len() && c != p && old(self).file()@.settled[c]
                ==> #[trigger] final(self).file()@.settled[c],
            final(self).past() == file_moved(
                old(self).past(),
                old(self).now().log,
                old(self).file().disk(),
                final(self).file().disk(),
            ),
            steps(
                old(self).file().disk(),
                final(self).file().disk(),
                |img: Image| keeps(old(self).file()@, p as int, img),
            ),
    {
        let r = self.file.write(p, d);
        self.past = Ghost(file_moved(self.past@, old(self).now().log, old(self).file.disk(), self.file.disk()));
        r
    }

    pub fn flush(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).log() == old(self).log(),
            final(self).file().disk().dead == (r is Err),
            r is Ok ==> final(self).file()@.pages == old(self).file()@.pages,
            r is Ok ==> forall|c: int| 0 <= c < old(self).file()@.pages.len() ==> #[trigger] final(self).file()@.settled[c],
            final(self).past() == file_moved(
                old(self).past(),
                old(self).now().log,
                old(self).file().disk(),
                final(self).file().disk(),
            ),
            steps(old(self).file().disk(), final(self).file().disk(), |img: Image| keeps(old(self).file()@, -1, img)),
    {
        let r = self.file.flush();
        self.past = Ghost(file_moved(self.past@, old(self).now().log, old(self).file.disk(), self.file.disk()));
        r
    }
}

} // verus!
