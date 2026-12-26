//! The database for a program that is not verified. The methods of `Db` have preconditions, which nobody checks for such a
//! caller; those of `Database` have none. A call that has no meaning now is refused with an error, and its `ensures`
//! say when that happens (`refusal`) and that nothing changed. All else is `TxnDb`'s contract, on `db()`.
//!
//! A call takes the database out of the handle and puts it back when it is done. So if a call panics (only a device can),
//! the handle is left empty and every later call is refused as `Closed`: nobody sees a half-changed database.
#[cfg(verus_only)]
use crate::db::{device, flushes, past, reopens, since};
use crate::db::Db;
use db_disk::disk::Disk;
#[cfg(verus_only)]
use db_disk::disk::{steps, Media};
#[cfg(verus_only)]
use db_disk::part::*;
#[cfg(verus_only)]
use db_txn::db::{born, crash_safe, crash_safe_commit, frame, same_risk, same_room, seek_event};
#[allow(unused_imports)]
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::batch::val_view;
use db_txn::heard::*;
use db_txn::key::{copy, succ_of};
use db_txn::range::copy_opt;
use db_disk::either::Flushes;
use dbpager::duo::Content;
#[cfg(verus_only)]
use dbpager::duo::{kind_found, kind_kept};
#[cfg(verus_only)]
use dbpager::kv::{harmless, recovers_to};
#[cfg(verus_only)]
use dbpager::pager::too_small;
#[cfg(verus_only)]
use dbpager::store::{gave_up, open_calls};
#[cfg(verus_only)]
use dbpager::refused::fair;
#[cfg(verus_only)]
use dbpager::vol::{checked_calls, gave_up_checked};
use dbpager::vol::{Loan, NotOpened};
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::{Chunk, DbError, Place, Scrub};
#[cfg(verus_only)]
use dbspec::seams::{ends, goes_on, opt_view, pair_view, pairs_view};
#[allow(unused_imports)]
use dbspec::serial::*;
use dbtree::big::MAX_VALUE;
use dbtree::node::MAX_KEY;
use vstd::prelude::*;

verus! {

/// Why a call did not do what it was asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// The device failed in an earlier call, or a call panicked. Open the database again.
    Closed,
    /// No open transaction has this id.
    NoTxn,
    /// A transaction that committed since this one began wrote a key this one read. It is gone; run it again.
    Conflict,
    /// From `put`: the key is longer than `MAX_KEY` bytes, or the value than `MAX_VALUE`. From a commit: the
    /// transaction does not fit in the log.
    TooBig,
    /// No room for more pages, or 2^64 transactions.
    Full,
    /// The device gave nothing for this page or table. What is stored is as it was.
    Read(Place),
    /// What is stored there is not what was written.
    Corrupt(Place),
    /// The device failed. The database is closed from here on.
    Io,
    /// Only from `shared`, while a flush runs beside other calls (`Shared::depart`): what was asked for needs the device. Ask again when it is back.
    Busy,
}

pub open spec fn error_of(e: DbError) -> Error {
    match e {
        DbError::Io => Error::Io,
        DbError::Read(w) => Error::Read(w),
        DbError::Corrupt(w) => Error::Corrupt(w),
        DbError::Full => Error::Full,
        DbError::TooBig => Error::TooBig,
        DbError::Conflict => Error::Conflict,
        DbError::Busy => Error::Busy,
    }
}

pub(crate) fn error(e: DbError) -> (r: Error)
    ensures
        r == error_of(e),
{
    match e {
        DbError::Io => Error::Io,
        DbError::Read(w) => Error::Read(w),
        DbError::Corrupt(w) => Error::Corrupt(w),
        DbError::Full => Error::Full,
        DbError::TooBig => Error::TooBig,
        DbError::Conflict => Error::Conflict,
        DbError::Busy => Error::Busy,
    }
}

/// Why a look at a database failed: the device did, or it was away.
pub open spec fn looked_in_vain(e: Error, faulty: bool, lent: bool) -> bool {
    if e is Busy {
        lent
    } else {
        (e is Read || e is Corrupt) && faulty
    }
}

/// The two ways a read fails.
pub(crate) fn read_error(e: DbError) -> (r: Error)
    ensures
        r is Read || r is Corrupt,
        e is Read || e is Corrupt ==> r == error_of(e),
{
    match e {
        DbError::Read(w) => Error::Read(w),
        DbError::Corrupt(w) => Error::Corrupt(w),
        _ => Error::Read(Place::Unsaid),
    }
}

/// `k` and `v` can be stored, if there is room for them: a commit can still find that the log or the file is too small.
pub open spec fn fits(k: Bytes, v: Bytes) -> bool {
    k.len() <= MAX_KEY && v.len() <= MAX_VALUE
}

/// The calls `c` of a transaction that began at `snap` took effect between the states `s0` and `s1`: at once if they wrote,
/// else when the transaction began.
pub open spec fn took_effect(c: Seq<TxEv>, snap: KvMap, s0: KvMap, s1: KvMap) -> bool {
    ||| legal(s0, c) && s1 == after(s0, c)
    ||| s1 == s0 && legal(snap, c) && after(snap, c) == snap
}

/// A call that touches no device and leaves the committed state, the starting point and every snapshot alone.
pub open spec fn quiet<D: Disk>(a: &Db<D>, b: &Db<D>) -> bool {
    &&& frame(a, b)
    &&& b.hist() == a.hist()
    &&& b.state() == a.state()
    &&& b.dead() == a.dead()
    &&& same_risk(a, b)
    &&& same_room(a, b)
}

/// `frame`, but the device may be lent in one and not in the other.
pub open spec fn but_lent<D: Disk>(a: &Db<D>, b: &Db<D>) -> bool {
    &&& b.init() == a.init()
    &&& b.faulty() == a.faulty()
    &&& b.made() == a.made()
    &&& forall|t: nat| #[trigger] born(a.history(), t) ==> born(b.history(), t) && b.snapshot(t) == a.snapshot(t)
}

/// Only the device went.
pub open spec fn lent_out<D: Disk>(a: &Db<D>, b: &Db<D>) -> bool {
    &&& but_lent(a, b)
    &&& b.history() == a.history()
    &&& b.hist() == a.hist()
    &&& b.state() == a.state()
    &&& b.dead() == a.dead()
    &&& same_risk(a, b)
    &&& forall|t: nat| #[trigger] b.active(t) == a.active(t)
    &&& forall|t: nat| #[trigger] b.snapshot(t) == a.snapshot(t)
    &&& same_room(a, b)
}

/// `quiet`, and `t` goes on seeing what it saw.
pub open spec fn read_only<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat) -> bool {
    &&& quiet(a, b)
    &&& b.active(t)
    &&& b.seen(t) == a.seen(t)
}

/// `put` or `delete` of a transaction.
pub open spec fn wrote1<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, w: Write) -> bool {
    &&& quiet(a, b)
    &&& b.active(t)
    &&& b.seen(t) == apply1(a.seen(t), w)
    &&& b.history() == a.history().push(Event::Call { t, ev: TxEv::Write(w) })
}

/// What `commit_lazy(t)` returned means.
pub open spec fn committed_lazy<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, r: Result<(), Error>) -> bool {
    &&& frame(a, b)
    &&& crash_safe(a, b)
    // the device was not written, or every commit before this one is durable now
    &&& r is Ok ==> b.hist() == a.hist() || b.waiting() <= 1
    &&& r is Ok ==> {
        &&& !b.dead()
        &&& b.history() == a.history().push(Event::Commit { t })
        &&& took_effect(calls(a.history(), t), a.snapshot(t), a.state(), b.state())
    }
    &&& r matches Err(e) ==> {
        &&& !(e is Closed || e is NoTxn)
        &&& b.state() == a.state()
        &&& e is Io <==> b.dead()
        &&& e is Conflict ==> overtaken(a.history(), t)
        &&& e is Io ==> a.faulty()
        &&& !(e is Conflict || e is Full || e is TooBig) ==> a.faulty()
        &&& e is Full ==> a.crowded(t)
        &&& e is Full || e is TooBig ==> !a.has_room(t)
        &&& !(e is Io) ==> same_room(a, b)
        &&& b.history() == a.history().push(
            if e is Io {
                Event::InDoubt { t }
            } else {
                Event::Abort { t }
            },
        )
    }
}

/// What `commit(t)` returned means.
pub open spec fn committed_now<D: Disk>(a: &Db<D>, b: &Db<D>, t: nat, r: Result<(), Error>) -> bool {
    let c = calls(a.history(), t);
    let h = a.history().push(Event::Commit { t });
    &&& frame(a, b)
    &&& crash_safe_commit(a, b, t)
    &&& r is Ok ==> {
        &&& !b.dead()
        &&& b.history() == h.push(Event::Sync)
        &&& took_effect(c, a.snapshot(t), a.state(), b.state())
    }
    &&& r matches Err(e) ==> {
        &&& !(e is Closed || e is NoTxn)
        &&& e is Io <==> b.dead()
        &&& e is Conflict ==> overtaken(a.history(), t)
        &&& e is Io ==> a.faulty()
        &&& !(e is Conflict || e is Full || e is TooBig) ==> a.faulty()
        &&& e is Full ==> a.crowded(t)
        &&& e is Full || e is TooBig ==> !a.has_room(t)
        &&& !(e is Io) ==> same_room(a, b)
        &&& e is Io ==> {
            ||| b.state() == a.state() && b.history() == a.history().push(Event::InDoubt { t })
            ||| b.history() == h && took_effect(c, a.snapshot(t), a.state(), b.state())
        }
        &&& !(e is Io) ==> b.state() == a.state() && b.history() == a.history().push(Event::Abort { t })
    }
}

/// The database on the device `D`.
pub struct Database<D: Disk> {
    /// `None`: a call panicked.
    db: Option<Box<Db<D>>>,
}

impl<D: Disk> Database<D> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.db matches Some(d) ==> d.inv()
    }

    /// No call has panicked; every call that returns keeps it so.
    pub closed spec fn whole(&self) -> bool {
        self.db is Some
    }

    /// The database inside, for `Db`'s spec functions.
    pub closed spec fn db(&self) -> Db<D> {
        *self.db->0
    }

    pub open spec fn closed(&self) -> bool {
        !self.whole() || self.db().dead()
    }

    /// What a call that starts a transaction or needs none is refused with.
    pub open spec fn refusal(&self) -> Option<Error> {
        if self.closed() {
            Some(Error::Closed)
        } else {
            None
        }
    }

    /// What a call on transaction `t` is refused with.
    pub open spec fn refusal_of(&self, t: nat) -> Option<Error> {
        if self.closed() {
            Some(Error::Closed)
        } else if !self.db().active(t) {
            Some(Error::NoTxn)
        } else {
            None
        }
    }

    /// What a call that needs the device, and no transaction, is refused with. The device is lent only in a database that is shared: `create`
    /// and `open` return one whose device is there, and no public call here lends it (`frame` says so).
    pub open spec fn refusal_out(&self) -> Option<Error> {
        if self.closed() {
            Some(Error::Closed)
        } else if self.db().lent() is Some {
            Some(Error::Busy)
        } else {
            None
        }
    }

    /// The same for a call on transaction `t`.
    pub open spec fn refusal_out_of(&self, t: nat) -> Option<Error> {
        if self.refusal_of(t) is Some {
            self.refusal_of(t)
        } else {
            self.refusal_out()
        }
    }

    /// The claim, of any database at any moment between two calls; what the program did before does not matter.
    /// `db::lemma_power_in_call` and `db::lemma_power_in_commit` say the same of a crash inside a call.
    pub proof fn theorem(tracked &self)
        requires
            self.whole(),
        ensures
            self.db().inv(),
            well_formed(self.db().history()),
            strictly_serializable(self.db().history(), self.db().init(), self.db().state()),
            past(&self.db()).len() > 0,
            past(&self.db()).last() == device(&self.db()).media,
            forall|n: Media| #[trigger]
                past(&self.db()).last().crashes_to(n) ==> reopens(
                    n,
                    |s: KvMap| crash_consistent(self.db().history(), self.db().init(), self.db().state(), s),
                ),
            !self.db().dead() && self.db().waiting() == 0 ==> forall|n: Media| #[trigger]
                past(&self.db()).last().crashes_to(n) ==> reopens(n, |s: KvMap| s == self.db().state()),
    {
        use_type_invariant(self);
        crate::db::theorem(&self.db());
        crate::db::lemma_past(&self.db());
    }

    /// How often a commit flushes, unless a call panicked: what the database was created with.
    pub fn flushes(&self) -> (r: Option<Flushes>)
        ensures
            r is Some <==> self.whole(),
            r matches Some(k) ==> k == flushes(&self.db()),
    {
        match &self.db {
            Some(d) => Some(crate::db::flushes_exec(d)),
            None => None,
        }
    }

    pub(crate) fn of(db: Box<Db<D>>) -> (r: Self)
        requires
            db.inv(),
        ensures
            r.whole(),
            r.db() == *db,
    {
        Database { db: Some(db) }
    }

    /// Takes the database out; `of` puts it back.
    pub(crate) fn take(&mut self) -> (r: Option<Box<Db<D>>>)
        ensures
            !final(self).whole(),
            r is Some <==> old(self).whole(),
            r matches Some(d) ==> *d == old(self).db() && d.inv(),
        no_unwind
    {
        let mut out = Database { db: None };
        core::mem::swap(self, &mut out);
        proof {
            use_type_invariant(&out);
        }
        out.db
    }

    /// A new, empty database on a device nobody looks at yet: a crash before this returns can leave anything. Of the device's
    /// blocks one is a header, two logs for batches of `log - 1` blocks follow, and the rest are pages and their tables.
    pub fn create(dev: D, log: u64) -> (r: Result<Self, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(d) ==> {
                &&& !d.closed()
                &&& d.db().lent() is None
                &&& d.db().history() == Seq::<Event>::empty()
                &&& d.db().init() == KvMap::empty()
                &&& d.db().state() == d.db().init()
                &&& steps(dev@, device(&d.db()), any())
                &&& d.db().store().kv().log_blocks() == log - 1
                &&& flushes(&d.db()) is Two
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        Self::create_for(dev, log, Content::Pairs)
    }

    /// `create`, and block 0 will say that the file was made for `what`: `Tables` only if all that is ever written there is what a SQL database would
    /// write, as in a copy of one. Nothing here depends on it; `dbpager::duo::made_for` reads it.
    pub fn create_for(dev: D, log: u64, what: Content) -> (r: Result<Self, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(d) ==> {
                &&& !d.closed()
                &&& d.db().lent() is None
                &&& d.db().history() == Seq::<Event>::empty()
                &&& d.db().init() == KvMap::empty()
                &&& d.db().state() == d.db().init()
                &&& steps(dev@, device(&d.db()), any())
                &&& d.db().store().kv().log_blocks() == log - 1
                &&& flushes(&d.db()) is Two
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        Self::create_as(dev, log, what, Flushes::Two)
    }

    /// `create_for`, of a database whose commits flush as often as `k` says (`db::create_as`).
    pub fn create_as(dev: D, log: u64, what: Content, k: Flushes) -> (r: Result<Self, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(d) ==> {
                &&& !d.closed()
                &&& d.db().lent() is None
                &&& d.db().history() == Seq::<Event>::empty()
                &&& d.db().init() == KvMap::empty()
                &&& d.db().state() == d.db().init()
                &&& steps(dev@, device(&d.db()), any())
                &&& d.db().store().kv().log_blocks() == log - 1
                &&& flushes(&d.db()) == k
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        match crate::db::create_as(dev, log, what, k) {
            Ok(d) => Ok(Self::of(Box::new(d))),
            Err(e) => Err(error(e)),
        }
    }

    /// Opens whatever the device holds, or refuses it and gives the device back with the reason (`db::open`, which reads
    /// every page in use).
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(d) ==> {
                let m = dev@.media;
                &&& !d.closed()
                &&& d.db().lent() is None
                &&& d.db().history() == Seq::<Event>::empty()
                &&& d.db().state() == d.db().init()
                &&& !dev@.faulty || !recovers_to(m).contains(None) ==> recovers_to(m).contains(Some(d.db().init()))
                &&& steps(dev@, device(&d.db()), any())
                &&& db_disk::disk::calls(dev@, device(&d.db())) <= checked_calls(flushes(&d.db()), d.db().store().kv().room().log as int, dev@.blocks() as int)
                &&& !recovers_to(m).contains(None) ==> harmless(dev@, device(&d.db()))
                &&& kind_found(dev@, !recovers_to(m).contains(None), flushes(&d.db()), since(&d.db()))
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
        match crate::db::open(dev) {
            Ok(d) => Ok(Self::of(Box::new(d))),
            Err(e) => Err(e),
        }
    }

    /// `open` of a file of one's own, in a time that does not grow with it: the caller vouches that this device holds what `create`
    /// made and only this program changed since (`lives::theorem_lives` then gives the precondition), crashes included. No page is
    /// looked at but the first; the log is written anew once, and the tables only if the device was made longer (`db::open_known`). Each page
    /// is checked when it is read, so one that rotted or was lost gives `Read` or `Corrupt` then, and no wrong answer. A file
    /// forged with good checksums is not noticed; `open` is for one that is not one's own.
    pub fn open_own(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            !recovers_to(dev@.media).contains(None),
        ensures
            r matches Ok(d) ==> {
                &&& !d.closed()
                &&& d.db().history() == Seq::<Event>::empty()
                &&& d.db().state() == d.db().init()
                &&& recovers_to(dev@.media).contains(Some(d.db().init()))
                &&& steps(dev@, device(&d.db()), any())
                &&& db_disk::disk::calls(dev@, device(&d.db())) <= open_calls(flushes(&d.db()), d.db().store().kv().room().log as int, dev@.blocks() as int)
                &&& harmless(dev@, device(&d.db()))
                &&& kind_found(dev@, true, flushes(&d.db()), since(&d.db()))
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
        match crate::db::open_known(dev) {
            Ok(d) => Ok(Self::of(Box::new(d))),
            Err(e) => Err(e),
        }
    }

    /// Whether no call has panicked.
    pub(crate) fn is_whole(&self) -> (r: bool)
        ensures
            r == self.whole(),
    {
        self.db.is_some()
    }

    pub fn is_closed(&self) -> (r: bool)
        ensures
            r == self.closed(),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.db {
            Some(d) => d.is_dead(),
            None => true,
        }
    }

    /// Whether `t` can still be used, or, on a closed database, aborted.
    pub fn is_active(&self, t: u64) -> (r: bool)
        ensures
            r == (self.whole() && self.db().active(t as nat)),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.db {
            Some(d) => d.is_active(t),
            None => false,
        }
    }

    /// The database, out of the handle, for a call that needs no transaction.
    fn enter(&mut self) -> (r: Result<Box<Db<D>>, Error>)
        ensures
            r matches Err(e) ==> old(self).refusal() == Some(e) && *final(self) == *old(self),
            r matches Ok(d) ==> old(self).refusal() is None && *d == old(self).db() && d.inv(),
    {
        if self.is_closed() {
            return Err(Error::Closed);
        }
        match self.take() {
            Some(d) => Ok(d),
            None => Err(Error::Closed),
        }
    }

    /// The database, out of the handle, for a call on `t`.
    fn enter_txn(&mut self, t: u64) -> (r: Result<Box<Db<D>>, Error>)
        ensures
            r matches Err(e) ==> old(self).refusal_of(t as nat) == Some(e) && *final(self) == *old(self),
            r matches Ok(d) ==> old(self).refusal_of(t as nat) is None && *d == old(self).db() && d.inv(),
    {
        if self.is_closed() {
            return Err(Error::Closed);
        }
        if !self.is_active(t) {
            return Err(Error::NoTxn);
        }
        self.enter()
    }

    /// `enter`, for a call that needs the device.
    fn enter_out(&mut self) -> (r: Result<Box<Db<D>>, Error>)
        ensures
            r matches Err(e) ==> old(self).refusal_out() == Some(e) && *final(self) == *old(self),
            r matches Ok(d) ==> old(self).refusal_out() is None && *d == old(self).db() && d.inv(),
    {
        if !self.is_closed() && self.is_lent() {
            return Err(Error::Busy);
        }
        self.enter()
    }

    fn enter_out_of(&mut self, t: u64) -> (r: Result<Box<Db<D>>, Error>)
        ensures
            r matches Err(e) ==> old(self).refusal_out_of(t as nat) == Some(e) && *final(self) == *old(self),
            r matches Ok(d) ==> old(self).refusal_out_of(t as nat) is None && *d == old(self).db() && d.inv(),
    {
        if self.is_active(t) && !self.is_closed() && self.is_lent() {
            return Err(Error::Busy);
        }
        self.enter_txn(t)
    }

    /// One step of a scrub: the next `n` pages in use from `from` on are read from the device, whatever is in memory, each with the table that says
    /// which version it should be. Begin with 0 and go on with `next` until it is `None`; between two steps the database can do all else.
    /// Every page covered is in the list `bad`, or was found as it was committed (`TreeKv::scrubbed`, `Pager::scrubbed`). It changes nothing.
    ///
    /// Not read are the blocks of the log and of the header. So of the pages that the log still has, `logged` of them, only what is in memory is
    /// known to be right; a checkpoint moves them to the file.
    pub fn check(&self, from: u64, n: u64) -> (r: Result<Scrub, Error>)
        ensures
            r matches Err(e) ==> self.refusal_out() == Some(e),
            r matches Ok(s) ==> {
                &&& self.refusal_out() is None
                &&& self.db().scrubbed(from, s)
                &&& s.bad@.len() > 0 ==> self.db().faulty()
            },
    {
        if self.is_closed() {
            return Err(Error::Closed);
        }
        if self.is_lent() {
            return Err(Error::Busy);
        }
        proof {
            use_type_invariant(self);
        }
        match &self.db {
            Some(d) => Ok(d.check(from, n)),
            None => Err(Error::Closed),
        }
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn set_cache(&self, pages: usize) {
        if let Some(d) = &self.db {
            d.keep(pages)
        }
    }

    /// Whether the device is out for a flush.
    pub(crate) fn is_lent(&self) -> (r: bool)
        requires
            self.whole(),
        ensures
            r == (self.db().lent() is Some),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.db {
            Some(d) => d.is_lent(),
            None => false,
        }
    }

    /// Lets go of the device for a flush (`TxnDb::lend`).
    pub(crate) fn lend(&mut self) -> (r: Option<Loan<D>>)
        requires
            old(self).refusal_out() is None,
        ensures
            final(self).whole(),
            lent_out(&old(self).db(), &final(self).db()),
            final(self).db().lent() == r,
            r matches Some(l) ==> l.inv(),
    {
        match self.enter_out() {
            Ok(mut d) => {
                let r = d.lend();
                *self = Self::of(d);
                r
            },
            Err(_) => None,
        }
    }

    /// The device is back: `sync`, from here.
    pub(crate) fn land(&mut self, l: Loan<D>, r: Result<(), DbError>, from: Ghost<Loan<D>>)
        requires
            old(self).whole(),
            old(self).db().lent() == Some(from@),
            from@.flushed(&l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            !old(self).db().dead(),
            final(self).whole(),
            final(self).db().lent() is None,
            ({
                let (a, b) = (old(self).db(), final(self).db());
                &&& but_lent(&a, &b)
                &&& crash_safe(&a, &b)
                &&& b.state() == a.state()
                &&& same_room(&a, &b)
                &&& r is Ok ==> !b.dead() && b.history() == a.history().push(Event::Sync)
                &&& r is Err ==> a.faulty() && b.dead() && b.history() == a.history()
            }),
    {
        match self.take() {
            Some(mut d) => {
                d.land(l, r, from);
                *self = Self::of(d);
            },
            None => {},
        }
    }

    /// Opens a transaction on the committed contents.
    pub fn begin(&mut self) -> (r: Result<u64, Error>)
        ensures
            old(self).refusal() matches Some(e) ==> r == Err::<u64, Error>(e) && *final(self) == *old(self),
            old(self).refusal() is None ==> {
                let (a, b) = (old(self).db(), final(self).db());
                &&& final(self).whole()
                &&& quiet(&a, &b)
                &&& r matches Ok(t) ==> {
                    &&& status(a.history(), t as nat) is Unborn
                    &&& b.history() == a.history().push(Event::Begin { t: t as nat })
                    &&& b.active(t as nat)
                    &&& b.snapshot(t as nat) == a.state()
                    &&& b.seen(t as nat) == a.state()
                }
                &&& r matches Err(e) ==> e is Full && b.history() == a.history()
                // there are no more numbers
                &&& r is Err ==> forall|t: nat| t < u64::MAX ==> #[trigger] born(a.history(), t)
            },
    {
        let mut d = self.enter()?;
        let r = d.begin();
        *self = Self::of(d);
        match r {
            Ok(t) => Ok(t),
            Err(e) => Err(error(e)),
        }
    }

    /// Reads `k` in `t`. After an error the transaction goes on.
    pub fn get(&mut self, t: u64, k: &[u8]) -> (r: Result<Option<Vec<u8>>, Error>)
        ensures
            old(self).refusal_out_of(t as nat) matches Some(e) ==> r == Err::<Option<Vec<u8>>, Error>(e) && *final(self) == *old(self),
            old(self).refusal_out_of(t as nat) is None ==> {
                let (a, b) = (old(self).db(), final(self).db());
                &&& final(self).whole()
                &&& read_only(&a, &b, t as nat)
                &&& r matches Ok(o) ==> {
                    &&& val_view(o) == lookup(a.seen(t as nat), k@)
                    &&& b.history() == a.history().push(Event::Call { t: t as nat, ev: TxEv::Get(k@, val_view(o)) })
                }
                &&& r matches Err(e) ==> (e is Read || e is Corrupt) && b.history() == a.history() && a.faulty()
            },
    {
        let mut d = self.enter_out_of(t)?;
        let r = d.get(t, k);
        *self = Self::of(d);
        match r {
            Ok(o) => Ok(o),
            Err(e) => Err(read_error(e)),
        }
    }

    /// The entries of `[lo, hi)` as `t` sees them, in key order; no upper bound when `hi` is `None`.
    pub fn scan(&mut self, t: u64, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            old(self).refusal_out_of(t as nat) matches Some(e) ==> r == Err::<Vec<(Vec<u8>, Vec<u8>)>, Error>(e) && *final(self)
                == *old(self),
            old(self).refusal_out_of(t as nat) is None ==> {
                let (a, b) = (old(self).db(), final(self).db());
                &&& final(self).whole()
                &&& read_only(&a, &b, t as nat)
                &&& r matches Ok(s) ==> {
                    &&& is_scan(pairs_view(s@), a.seen(t as nat), lo@, opt_view(hi))
                    &&& b.history() == a.history().push(
                        Event::Call { t: t as nat, ev: TxEv::Scan(lo@, opt_view(hi), pairs_view(s@)) },
                    )
                }
                &&& r matches Err(e) ==> (e is Read || e is Corrupt) && b.history() == a.history() && a.faulty()
            },
    {
        let mut d = self.enter_out_of(t)?;
        let r = d.scan(t, lo, hi);
        *self = Self::of(d);
        match r {
            Ok(s) => Ok(s),
            Err(e) => Err(read_error(e)),
        }
    }

    /// The first entry at or after `from` as `t` sees it.
    pub fn seek(&mut self, t: u64, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Error>)
        ensures
            old(self).refusal_out_of(t as nat) matches Some(e) ==> r == Err::<Option<(Vec<u8>, Vec<u8>)>, Error>(e) 
                && *final(self) == *old(self),
            old(self).refusal_out_of(t as nat) is None ==> {
                let (a, b) = (old(self).db(), final(self).db());
                &&& final(self).whole()
                &&& read_only(&a, &b, t as nat)
                &&& r matches Ok(o) ==> {
                    &&& is_seek(pair_view(o), a.seen(t as nat), from@)
                    &&& b.history() == a.history().push(Event::Call { t: t as nat, ev: seek_event(from@, pair_view(o)) })
                }
                &&& r matches Err(e) ==> (e is Read || e is Corrupt) && b.history() == a.history() && a.faulty()
            },
    {
        let mut d = self.enter_out_of(t)?;
        let r = d.seek(t, from);
        *self = Self::of(d);
        match r {
            Ok(o) => Ok(o),
            Err(e) => Err(read_error(e)),
        }
    }

    /// `get`, by a shared reference: the database is told of it later (`tell`), from `h`.
    pub(crate) fn look(&self, t: u64, k: &[u8], h: &mut Heard) -> (r: Result<Option<Vec<u8>>, Error>)
        requires
            self.whole() ==> old(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat)),
        ensures
            self.refusal_of(t as nat) matches Some(e) ==> r == Err::<Option<Vec<u8>>, Error>(e) && *final(h) == *old(h),
            self.refusal_of(t as nat) is None ==> {
                &&& final(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat))
                &&& r matches Ok(o) ==> {
                    &&& val_view(o) == lookup(self.db().seen(t as nat), k@)
                    &&& final(h)@ == old(h)@.push(TxEv::Get(k@, val_view(o)))
                }
                &&& r matches Err(e) ==> looked_in_vain(e, self.db().faulty(), self.db().lent() is Some) && *final(h) == *old(h)
            },
    {
        let d = self.seen_by(t)?;
        match d.look(t, k) {
            Ok((o, own)) => {
                h.got(k, own, Ghost(val_view(o)), Ghost(d.snapshot(t as nat)), Ghost(calls(d.history(), t as nat)));
                Ok(o)
            },
            Err(e) => Err(if d.is_lent() { Error::Busy } else { read_error(e) }),
        }
    }

    /// `scan`, in the same way.
    pub(crate) fn look_scan(&self, t: u64, lo: &[u8], hi: Option<&[u8]>, h: &mut Heard) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, Error>)
        requires
            self.whole() ==> old(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat)),
        ensures
            self.refusal_of(t as nat) matches Some(e) ==> r == Err::<Vec<(Vec<u8>, Vec<u8>)>, Error>(e) && *final(h) == *old(h),
            self.refusal_of(t as nat) is None ==> {
                &&& final(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat))
                &&& r matches Ok(s) ==> {
                    &&& is_scan(pairs_view(s@), self.db().seen(t as nat), lo@, opt_view(hi))
                    &&& final(h)@ == old(h)@.push(TxEv::Scan(lo@, opt_view(hi), pairs_view(s@)))
                }
                &&& r matches Err(e) ==> looked_in_vain(e, self.db().faulty(), self.db().lent() is Some) && *final(h) == *old(h)
            },
    {
        let d = self.seen_by(t)?;
        match d.look_scan(t, lo, hi) {
            Ok(s) => {
                let top = match hi {
                    Some(x) => Some(copy(x)),
                    None => None,
                };
                h.scanned(copy(lo), top, Ghost(pairs_view(s@)), Ghost(d.snapshot(t as nat)), Ghost(calls(d.history(), t as nat)));
                Ok(s)
            },
            Err(e) => Err(if d.is_lent() { Error::Busy } else { read_error(e) }),
        }
    }

    /// `TxnDb::chunk` to the last key, in the same way.
    pub(crate) fn look_chunk(&self, t: u64, from: &[u8], most: usize, h: &mut Heard) -> (r: Result<Chunk, Error>)
        requires
            self.whole() ==> old(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat)),
            most > 0,
        ensures
            self.refusal_of(t as nat) matches Some(e) ==> r == Err::<Chunk, Error>(e) && *final(h) == *old(h),
            self.refusal_of(t as nat) is None ==> {
                &&& final(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat))
                &&& r matches Ok(c) ==> {
                    &&& is_scan(pairs_view(c.rows@), self.db().seen(t as nat), from@, ends(c.next, None))
                    &&& goes_on(c.next, from@, None)
                    &&& c.next is Some ==> c.rows@.len() > 0
                    &&& c.rows@.len() <= most
                    &&& final(h)@ == old(h)@.push(TxEv::Scan(from@, ends(c.next, None), pairs_view(c.rows@)))
                }
                &&& r matches Err(e) ==> looked_in_vain(e, self.db().faulty(), self.db().lent() is Some) && *final(h) == *old(h)
            },
    {
        let d = self.seen_by(t)?;
        match d.look_chunk(t, from, None, most) {
            Ok(c) => {
                let hi = match &c.next {
                    Some(x) => Some(copy(x.as_slice())),
                    None => None,
                };
                h.scanned(copy(from), hi, Ghost(pairs_view(c.rows@)), Ghost(d.snapshot(t as nat)), Ghost(calls(d.history(), t as nat)));
                Ok(c)
            },
            Err(e) => Err(if d.is_lent() { Error::Busy } else { read_error(e) }),
        }
    }

    /// `seek`, in the same way.
    pub(crate) fn look_seek(&self, t: u64, from: &[u8], h: &mut Heard) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Error>)
        requires
            self.whole() ==> old(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat)),
        ensures
            self.refusal_of(t as nat) matches Some(e) ==> r == Err::<Option<(Vec<u8>, Vec<u8>)>, Error>(e) && *final(h) == *old(h),
            self.refusal_of(t as nat) is None ==> {
                &&& final(h).of(self.db().snapshot(t as nat), calls(self.db().history(), t as nat))
                &&& r matches Ok(o) ==> {
                    &&& is_seek(pair_view(o), self.db().seen(t as nat), from@)
                    &&& final(h)@ == old(h)@.push(seek_event(from@, pair_view(o)))
                }
                &&& r matches Err(e) ==> looked_in_vain(e, self.db().faulty(), self.db().lent() is Some) && *final(h) == *old(h)
            },
    {
        let d = self.seen_by(t)?;
        match d.look_seek(t, from) {
            Ok(o) => {
                let top = match &o {
                    Some(e) => Some(succ_of(&e.0)),
                    None => None,
                };
                let ghost v = pair_view(o);
                let ghost rows = match v {
                    Some(e) => seq![e],
                    None => Seq::empty(),
                };
                proof {
                    db_txn::seek::lemma_seek_scan(v, d.seen(t as nat), from@);
                }
                h.scanned(copy(from), top, Ghost(rows), Ghost(d.snapshot(t as nat)), Ghost(calls(d.history(), t as nat)));
                Ok(o)
            },
            Err(e) => Err(if d.is_lent() { Error::Busy } else { read_error(e) }),
        }
    }

    /// The database, for a look by `t`.
    fn seen_by(&self, t: u64) -> (r: Result<&Db<D>, Error>)
        ensures
            r matches Err(e) ==> self.refusal_of(t as nat) == Some(e),
            r matches Ok(d) ==> self.refusal_of(t as nat) is None && *d == self.db() && d.inv(),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.db {
            None => Err(Error::Closed),
            Some(d) => if d.is_dead() {
                Err(Error::Closed)
            } else if !d.is_active(t) {
                Err(Error::NoTxn)
            } else {
                Ok(&**d)
            },
        }
    }

    /// `t` made the reads `h`.
    pub(crate) fn tell(&mut self, t: u64, h: Heard)
        requires
            old(self).refusal_of(t as nat) is None,
            h.of(old(self).db().snapshot(t as nat), calls(old(self).db().history(), t as nat)),
        ensures
            final(self).whole(),
            read_only(&old(self).db(), &final(self).db(), t as nat),
            final(self).db().history() == old(self).db().history() + events(t as nat, h@),
            calls(final(self).db().history(), t as nat) == calls(old(self).db().history(), t as nat) + h@,
    {
        if let Ok(mut d) = self.enter_txn(t) {
            d.tell(t, h);
            *self = Self::of(d);
        }
    }

    /// Stores `v` under `k` in `t`. No other transaction sees it before `t` commits. `TooBig`, exactly when the two do not
    /// fit, changes nothing.
    pub fn put(&mut self, t: u64, k: &[u8], v: &[u8]) -> (r: Result<(), Error>)
        ensures
            old(self).refusal_of(t as nat) matches Some(e) ==> r == Err::<(), Error>(e) && *final(self) == *old(self),
            old(self).refusal_of(t as nat) is None && !fits(k@, v@) ==> r == Err::<(), Error>(Error::TooBig) && *final(self)
                == *old(self),
            old(self).refusal_of(t as nat) is None && fits(k@, v@) ==> {
                &&& r is Ok
                &&& final(self).whole()
                &&& wrote1(&old(self).db(), &final(self).db(), t as nat, (k@, Some(v@)))
            },
    {
        if !self.is_closed() && self.is_active(t) && (k.len() > MAX_KEY || v.len() > MAX_VALUE) {
            return Err(Error::TooBig);
        }
        let mut d = self.enter_txn(t)?;
        d.write(t, copy(k), Some(copy(v)));
        *self = Self::of(d);
        Ok(())
    }

    /// Deletes `k` in `t`, if it is there.
    pub fn delete(&mut self, t: u64, k: &[u8]) -> (r: Result<(), Error>)
        ensures
            old(self).refusal_of(t as nat) matches Some(e) ==> r == Err::<(), Error>(e) && *final(self) == *old(self),
            old(self).refusal_of(t as nat) is None ==> {
                &&& r is Ok
                &&& final(self).whole()
                &&& wrote1(&old(self).db(), &final(self).db(), t as nat, (k@, None))
            },
    {
        let mut d = self.enter_txn(t)?;
        d.write(t, copy(k), None);
        *self = Self::of(d);
        Ok(())
    }

    /// Ends `t` and forgets its writes. Also on a database whose device failed.
    pub fn abort(&mut self, t: u64) -> (r: Result<(), Error>)
        ensures
            !old(self).whole() ==> r == Err::<(), Error>(Error::Closed) && *final(self) == *old(self),
            old(self).whole() && !old(self).db().active(t as nat) ==> r == Err::<(), Error>(Error::NoTxn) && *final(self)
                == *old(self),
            old(self).whole() && old(self).db().active(t as nat) ==> {
                &&& r is Ok
                &&& final(self).whole()
                &&& quiet(&old(self).db(), &final(self).db())
                &&& final(self).db().history() == old(self).db().history().push(Event::Abort { t: t as nat })
            },
    {
        if !self.is_active(t) {
            return Err(
                if self.db.is_none() {
                    Error::Closed
                } else {
                    Error::NoTxn
                },
            );
        }
        match self.take() {
            Some(mut d) => {
                d.abort(t);
                *self = Self::of(d);
                Ok(())
            },
            None => Err(Error::Closed),
        }
    }

    /// Commits `t`, visible at once and durable from the next `sync` that returns `Ok`. After any error `t` has ended; only
    /// after `Io` may a crash keep it.
    /// Until then it is in this process's memory, and lost when that ends or the database is dropped, however orderly.
    pub fn commit_lazy(&mut self, t: u64) -> (r: Result<(), Error>)
        ensures
            old(self).refusal_out_of(t as nat) matches Some(e) ==> r == Err::<(), Error>(e) && *final(self) == *old(self),
            old(self).refusal_out_of(t as nat) is None ==> final(self).whole() && committed_lazy(
                &old(self).db(),
                &final(self).db(),
                t as nat,
                r,
            ),
    {
        let mut d = self.enter_out_of(t)?;
        let r = d.commit_lazy(t);
        *self = Self::of(d);
        match r {
            Ok(()) => Ok(()),
            Err(e) => Err(error(e)),
        }
    }

    /// Returns `Ok` when every commit so far will survive any crash.
    pub fn sync(&mut self) -> (r: Result<(), Error>)
        ensures
            old(self).refusal_out() is None && r is Err ==> old(self).db().faulty(),
            old(self).refusal_out() matches Some(e) ==> r == Err::<(), Error>(e) && *final(self) == *old(self),
            old(self).refusal_out() is None ==> {
                let (a, b) = (old(self).db(), final(self).db());
                &&& final(self).whole()
                &&& frame(&a, &b)
                &&& crash_safe(&a, &b)
                &&& b.state() == a.state()
                &&& same_room(&a, &b)
                &&& r is Ok ==> !b.dead() && b.history() == a.history().push(Event::Sync)
                &&& r matches Err(e) ==> e is Io && b.dead() && b.history() == a.history()
            },
    {
        let mut d = self.enter_out()?;
        let r = d.sync();
        *self = Self::of(d);
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(Error::Io),
        }
    }

    /// Commits `t` durably. After any error `t` has ended; after `Io` it is there whole or not at all when the database is
    /// opened again, after any other it left no trace.
    pub fn commit(&mut self, t: u64) -> (r: Result<(), Error>)
        ensures
            old(self).refusal_out_of(t as nat) matches Some(e) ==> r == Err::<(), Error>(e) && *final(self) == *old(self),
            old(self).refusal_out_of(t as nat) is None ==> final(self).whole() && committed_now(
                &old(self).db(),
                &final(self).db(),
                t as nat,
                r,
            ),
    {
        let mut d = self.enter_out_of(t)?;
        let r = d.commit(t);
        *self = Self::of(d);
        match r {
            Ok(()) => Ok(()),
            Err(e) => Err(error(e)),
        }
    }
}

} // verus!

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Closed => write!(f, "the database is closed: its device failed earlier, or a call panicked"),
            Error::NoTxn => write!(f, "the transaction has ended"),
            Error::Conflict => write!(f, "another transaction changed what this one read; run it again"),
            Error::TooBig => write!(f, "the key or the value is too long, or the transaction does not fit the log"),
            Error::Full => write!(f, "there is no room for more pages"),
            Error::Read(w) => write!(f, "the device does not give what is stored: {w:?}"),
            Error::Corrupt(w) => write!(f, "damaged: {w:?}"),
            Error::Io => write!(f, "the device failed; open the database again to see what was kept"),
            Error::Busy => write!(f, "the device is out for a flush; ask again"),
        }
    }
}

impl std::error::Error for Error {}
