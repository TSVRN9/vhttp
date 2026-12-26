//! The volume: a fixed number of pages, updated many at a time, atomically also across a crash. A batch is one log record;
//! the page file is written only from the log (`checkpoint`), when the log is full.
use crate::cache::*;
use crate::duo::*;
use crate::fmt::copy;
#[allow(unused_imports)]
use crate::patch::apply;
use crate::redo::*;
use crate::refused::*;
use crate::store::*;
use crate::table::*;
use crate::update::harm;
#[allow(unused_imports)]
use crate::tree::*;
use db_disk::crc::read_le32;
use db_disk::disk::*;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_disk::either::{lemma_blocks, lemma_blocks_more};
use db_disk::either::Flushes;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::part::*;
#[allow(unused_imports)]
use db_disk::wal::*;
#[cfg(verus_only)]
use dbspec::lift::lemma_atomic_trans;
use dbspec::seams::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// --- recovery ---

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
    if file_ok(img) {
        let s = lemma_file_ok(img);
        assert(rec(img, Some(s)));
        assert(outcomes(m).contains(Some(s)));
    } else {
        assert(rec(img, None));
        assert(outcomes(m).contains(None));
    }
}

/// If no crash outcome is a file that cannot be read, recovery is sure to succeed.
pub proof fn lemma_readable(m: Media)
    requires
        !after_crash(m, None),
    ensures
        file_sure(m),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies file_ok(img) by {
        assert(!rec(img, None));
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
    pub why: Refused,
    pub dev: D,
}

/// Pages `lo..hi` hold something.
pub open spec fn stored_from(s: Pgs, lo: int, hi: int) -> bool {
    forall|p: int| lo <= p < hi ==> #[trigger] s[p] is Some
}

/// `bad` names page `p`, or the table that says where it is.
pub open spec fn page_bad(bad: Seq<Damage>, p: u64) -> bool {
    exists|i: int| 0 <= i < bad.len() && (#[trigger] bad[i]).place.is_of(p)
}

/// Of the pages `lo..hi` each is in `bad`, or `got`, what was read, has it as `s` does.
pub open spec fn checked(s: Pgs, lo: int, hi: int, bad: Seq<Damage>, got: Map<u64, Seq<u8>>) -> bool {
    forall|p: u64| lo <= p < hi ==> #[trigger] page_bad(bad, p) || got.contains_key(p) && s[p as int] == Some(got[p])
}

proof fn lemma_checked_more(s: Pgs, lo: int, p: int, b0: Seq<Damage>, g0: Map<u64, Seq<u8>>, b1: Seq<Damage>, g1: Map<u64, Seq<u8>>)
    requires
        checked(s, lo, p, b0, g0),
        0 <= lo <= p <= u64::MAX,
        b0.len() <= b1.len(),
        forall|i: int| 0 <= i < b0.len() ==> b1[i] == #[trigger] b0[i],
        forall|q: u64| q != p && #[trigger] g0.contains_key(q) ==> g1.contains_key(q) && g1[q] == g0[q],
        page_bad(b1, p as u64) || g1.contains_key(p as u64) && s[p] == Some(g1[p as u64]),
    ensures
        checked(s, lo, p + 1, b1, g1),
{
    assert forall|q: u64| lo <= q < p + 1 implies #[trigger] page_bad(b1, q) || g1.contains_key(q) && s[q as int] == Some(g1[q]) by {
        if q < p {
            if page_bad(b0, q) {
                let i = choose|i: int| 0 <= i < b0.len() && (#[trigger] b0[i]).place.is_of(q);
                assert(b1[i].place.is_of(q));
            }
        }
    }
}

/// What a damaged block makes of a read.
fn read_failed(e: Damage) -> (r: DbError)
    ensures
        r is Read || r is Corrupt,
        forall|p: u64| #[trigger] e.place.is_of(p) ==> r.blames(p),
{
    match e.kind {
        Harm::Unreadable => DbError::Read(e.place),
        Harm::Wrong => DbError::Corrupt(e.place),
    }
}

/// The last thing `ws` writes to page `b`.
pub open spec fn last_write(ws: Seq<(u64, Arc<Vec<u8>>)>, b: int) -> Option<Seq<u8>>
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

/// No page twice.
pub open spec fn once(ws: Seq<(u64, Arc<Vec<u8>>)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ws.len() ==> (#[trigger] ws[i]).0 != (#[trigger] ws[j]).0
}

/// How many of `ws` are not in `m`.
spec fn news(ws: Seq<(u64, Arc<Vec<u8>>)>, m: Map<u64, Seq<u8>>) -> nat
    decreases ws.len(),
{
    if ws.len() == 0 {
        0
    } else {
        news(ws.drop_last(), m) + if m.contains_key(ws.last().0) {
            0nat
        } else {
            1
        }
    }
}

/// `rec`, done over where `m` is what the log leaves, writes `ws`.
spec fn records(rec: Seq<u8>, ws: Seq<(u64, Arc<Vec<u8>>)>, m: Map<u64, Seq<u8>>) -> bool {
    &&& rec.len() <= ws.len() * ENTRY
    &&& news(ws, m) * ENTRY <= rec.len()
    &&& forall|b: int| #[trigger] rec_on(rec, b, at(m, b)) == or(last_write(ws, b), at(m, b))
}

/// `ws` written in order.
pub open spec fn put_all(s: Pgs, ws: Seq<(u64, Arc<Vec<u8>>)>) -> Pgs {
    Seq::new(s.len(), |b: int| or(last_write(ws, b), s[b]))
}

/// A call of the store as a step of the history.
proof fn lemma_step(d0: DiskState, d1: DiskState, s: Pgs, t: Pgs)
    requires
        steps(d0, d1, only(s, t)),
    ensures
        atomic(hist_of(d0.trace), hist_of(d1.trace), s, t),
{
    hide(rec);
    hide(file_ok);
    let (h0, h1) = (hist_of(d0.trace), hist_of(d1.trace));
    let p = only(s, t);
    assert forall|k: int| 0 <= k < h0.len() implies #[trigger] h1[k] == h0[k] by {
        assert(d1.trace.take(d0.trace.len() as int)[k] == d1.trace[k]);
    }
    assert forall|k: int| h0.len() <= k < h1.len() implies possible(#[trigger] h1[k]) by {
        lemma_possible(d1.trace[k]);
    }
    assert forall|k: int, r: Option<Pgs>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r == Some(s) || r == Some(t) by {
        let m = d1.trace[k];
        assert(after_crash(m, r));
        let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
        assert(p(img));
    }
}

/// While a file is opened, and when that failed, a crash leads nowhere it could not lead before.
proof fn lemma_opened(d0: DiskState, d1: DiskState)
    requires
        steps(d0, d1, tame(d0.media)),
    ensures
        unhurt(d0, d1),
{
    hide(rec);
    hide(file_ok);
    assert forall|k: int| d0.trace.len() <= k < d1.trace.len() implies no_new(d0.media, #[trigger] d1.trace[k]) by {
        let m = d1.trace[k];
        lemma_possible(m);
        assert forall|r: Option<Pgs>| #[trigger] outcomes(m).contains(r) implies after_crash(d0.media, r) by {
            let img = choose|img: Image| #[trigger] m.crash_image(img) && rec(img, r);
            assert(tame(d0.media)(img));
        }
    }
}

// --- the volume ---

/// Pages of a volume on a device of `blocks` with a log of `log`: the device but for the header, the log twice, each time with its mirrors,
/// and the tables, four blocks in 512.
pub open spec fn pages_with(blocks: nat, log: nat) -> int {
    page_count(blocks - 1 - parts_for(log as int))
}

/// The blocks a device needs for `pages` pages beside a log of `log` blocks.
pub fn blocks_for(log: u64, pages: u64) -> (n: u64)
    requires
        5 <= log <= MAX_LOG,
        pages <= MOST,
    ensures
        pages_with(n as nat, log as nat) == pages,
        n > parts_for(log as int),
{
    proof {
        lemma_parts_for(log as int);
    }
    let r = pages % 508;
    let b = pages / 508 * 512 + if r > 0 {
        r + 4
    } else {
        0
    };
    assert(page_count(b as int) == pages);
    1 + parts(log) + b
}

/// The blocks of both logs: the pages begin after them.
pub fn parts(log: u64) -> (k: u64)
    requires
        5 <= log <= MAX_LOG,
    ensures
        k == parts_for(log as int),
        k <= 4_000_000,
{
    2 * (log + 4 + (log + 4) / 1360)
}

/// The longest log, 4 GB: one is held in memory when it is opened.
pub const MAX_LOG: u64 = 1_000_000;

/// The device is too small for such a log, or the log is too short or too long.
pub open spec fn no_room(blocks: nat, log: nat) -> bool {
    log < 5 || log > MAX_LOG || parts_for(log as int) >= blocks
}

/// Bytes of a batch's record, checked not to overflow: a batch of `n` pages is refused beyond this.
pub const MAX_BATCH: usize = 1_000_000;

/// The device, away from its volume for a flush, with the batches that wait for it.
pub struct Loan<D: Disk> {
    store: Store<D>,
    /// The log's pages, if they are to go where they belong after the flush.
    over: Option<Pages>,
    /// They did, or that failed.
    moved: bool,
}

/// `over` is what the log of `s` leaves on each page, and all of `s` that holds nothing else is settled.
spec fn lies_on<D: Disk>(s: Store<D>, over: Map<u64, Seq<u8>>) -> bool {
    &&& covers(s.file(), s.synced())
    &&& covers(s.file(), s.synced() + s.buffered())
    &&& paged(over, s.count())
    &&& forall|b: int| 0 <= b < s.count() ==> #[trigger] at(over, b) == top(s.synced() + s.buffered(), b)
}

impl<D: Disk> Loan<D> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.store.inv()
        &&& !self.store.dead()
        &&& !self.moved
        &&& self.over matches Some(t) ==> t.inv() && lies_on(self.store, t@)
    }

    pub closed spec fn dev(&self) -> DiskState {
        self.store.dev()
    }

    /// The flush will empty the log too.
    pub closed spec fn tidies(&self) -> bool {
        self.over is Some
    }

    /// `b` is this loan after a `flush` that did or did not work.
    pub closed spec fn flushed(&self, b: &Self, ok: bool) -> bool {
        if b.moved {
            self.over matches Some(t) && exists|m: Store<D>| #[trigger] self.store.flushed(&m, true) && m.emptied(&b.store, t@.len(), ok)
        } else {
            self.store.flushed(&b.store, ok)
        }
    }

    /// Writes and flushes what waits, and if the loan is for that too, moves the log's pages where they belong. The volume it came from
    /// does not see it before `Vol::land`. If what a checkpoint needs can't be read, the log stays as it is: the batches are durable,
    /// and the call that needs the room will say what is wrong.
    pub fn flush(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
        ensures
            old(self).flushed(final(self), r is Ok),
            r matches Err(e) ==> e is Io,
    {
        let ghost o = *self;
        if self.store.sync().is_err() {
            return Err(DbError::Io);
        }
        let ghost m = self.store;
        if let Some(over) = &self.over {
            proof {
                assert(m.synced() == o.store.synced() + o.store.buffered());
                assert(covers(m.file(), m.synced())) by {
                    lemma_covers_on(o.store, m);
                }
            }
            if let Ok(lows) = self.store.gather(over) {
                self.moved = true;
                if self.store.checkpoint(over, lows).is_err() {
                    return Err(DbError::Io);
                }
            }
        }
        Ok(())
    }
}

/// After a flush all that the log does not hold is still settled.
proof fn lemma_covers_on<D: Disk>(a: Store<D>, b: Store<D>)
    requires
        a.inv(),
        !a.dead(),
        a.flushed(&b, true),
        covers(a.file(), a.synced() + a.buffered()),
    ensures
        covers(b.file(), b.synced()),
{
    a.lemma_file();
    b.lemma_file();
}

pub struct Vol<D: Disk> {
    /// `None` while it is lent.
    store: Option<Store<D>>,
    /// What was lent, as it left.
    left: Ghost<Loan<D>>,
    /// Pages.
    n: u64,
    /// What the log's records leave on each page.
    over: Pages,
    /// Blocks the empty log has room for.
    cap: u64,
    /// How often a commit flushes.
    flushes: Flushes,
    /// Pages read from the file.
    cache: Cache,
}

impl<D: Disk> Vol<D> {
    /// The store as this volume knows it: while it is lent, as it left.
    spec fn st(&self) -> Store<D> {
        match self.store {
            Some(s) => s,
            None => self.left@.store,
        }
    }

    /// What is lent. Everything else that is said of a volume is as if it were still here: nothing has happened to it that this
    /// volume knows of, and what it is for is known when it lands.
    pub closed spec fn lent(&self) -> Option<Loan<D>> {
        match self.store {
            Some(_) => None,
            None => Some(self.left@),
        }
    }

    fn here(&self) -> (r: &Store<D>)
        requires
            self.lent() is None,
        ensures
            *r == self.st(),
    {
        match &self.store {
            Some(s) => s,
            None => vstd::pervasive::unreached(),
        }
    }

    fn here_mut(&mut self) -> (r: &mut Store<D>)
        requires
            old(self).lent() is None,
        ensures
            *r == old(self).st(),
            *final(self) == (Vol { store: Some(*final(r)), ..*old(self) }),
    {
        match &mut self.store {
            Some(s) => s,
            None => vstd::pervasive::unreached(),
        }
    }

    /// It is lent only for a flush that some batch waits for.
    pub proof fn lemma_lent(&self)
        requires
            self.inv(),
            self.lent() is Some,
        ensures
            !self.dead(),
            !self.idle(),
    {
        reveal(Vol::out);
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn keep(&self, pages: usize) {
        self.cache.resize(pages)
    }

    pub fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    {
        self.store.is_none()
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.st().inv()
        &&& self.n == self.st().count()
        &&& self.cap == self.st().cap()
        &&& self.flushes == self.st().flushes()
        &&& self.cap >= 2
        &&& self.st().count() < usize::MAX
        &&& !self.dead() ==> self.ready()
        &&& self.store is None ==> self.out()
    }

    /// What was lent knows the log's pages as this volume does.
    #[verifier::opaque]
    spec fn out(&self) -> bool {
        let l = self.left@;
        &&& !self.idle()
        &&& !self.dead()
        &&& l.inv()
        &&& l.over matches Some(t) ==> t@ == self.over@
    }

    pub closed spec fn ready(&self) -> bool {
        let rs = self.recs();
        &&& covers(self.st().file(), self.st().synced())
        &&& self.over.inv()
        &&& paged(self.over@, self.st().count())
        &&& forall|b: int| 0 <= b < self.st().count() ==> #[trigger] at(self.over@, b) == top(rs, b)
        &&& self.over@.len() * ENTRY <= encode(rs).len()
        &&& self.cache.clean() == self.clean()
    }

    /// The log's records, those that wait for a `sync` last.
    spec fn recs(&self) -> Records {
        self.st().synced() + self.st().buffered()
    }

    /// What a page read from the file is.
    spec fn clean(&self) -> Clean {
        Clean { pages: self.pgs(), faulty: self.faulty() }
    }

    pub closed spec fn dead(&self) -> bool {
        self.st().dead()
    }

    /// Pages of the log held in memory.
    pub closed spec fn held(&self) -> nat {
        self.over@.len()
    }

    /// No more than the log has blocks, whatever the size of the file. Besides these the cache has at most `PAGES`, rounded up.
    pub proof fn lemma_held(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.held() <= self.cap(),
    {
        self.st().lemma_size();
        let (h, c) = (self.held() as int, self.cap() as int);
        let l = self.flushes.load() as int;
        assert(h <= c) by (nonlinear_arith)
            requires
                h * 4104 <= l * (c + 2) - 4108,
                0 <= l <= 4076,
                0 <= c,
        ;
    }

    /// One of the devices may fail. The same over a volume's whole life.
    pub closed spec fn faulty(&self) -> bool {
        self.st().faulty()
    }

    /// How often a commit flushes, as `create` was told. The same over the file's whole life.
    pub closed spec fn flushes(&self) -> Flushes {
        self.flushes
    }

    /// The state of the trace from which on block 0 has said that, whenever a crash comes (`dbpager::duo::Duo::since`).
    pub closed spec fn since(&self) -> nat {
        self.st().since()
    }

    /// A crash now, or in any call since the file was made or opened, leaves a file with the same kind of log.
    pub proof fn lemma_kind(&self)
        requires
            self.inv(),
        ensures
            self.since() < self.dev().trace.len(),
            always(self.dev().trace, self.since() as int, self.flushes()),
    {
        self.st().lemma_kind();
    }

    pub fn flushes_exec(&self) -> (k: Flushes)
        ensures
            k == self.flushes(),
    {
        self.flushes
    }

    /// Blocks the empty log has room for. The same over a volume's whole life.
    pub closed spec fn cap(&self) -> nat {
        self.cap as nat
    }

    /// Blocks of the log not in use, those of the batches that wait for a `sync` among them.
    pub closed spec fn free(&self) -> int {
        self.st().room()
    }

    /// Bytes of the log that wait for a `sync`.
    pub closed spec fn queue(&self) -> nat {
        encode(self.st().buffered()).len()
    }

    /// The committed pages.
    pub closed spec fn pgs(&self) -> Pgs {
        redo(self.st().file().pages, self.recs())
    }

    /// What a read of page `b` of the file can find.
    pub closed spec fn gives(&self, b: int) -> ISet<Option<Seq<u8>>> {
        self.st().file().gives[b]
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
        self.st().lemma_file();
        assert(self.picks(self.pgs())) by {
            assert forall|b: int| 0 <= b < self.pgs().len() && self.pgs()[b] is None implies self.gives(b).contains(#[trigger] self.pgs()[b]) by {
                assert(self.st().file().pages[b] is None);
            }
        }
    }

    /// The pages a crash returns to: the committed ones when the last `sync` returned.
    pub closed spec fn safe(&self) -> Pgs {
        redo(self.st().file().pages, self.st().synced())
    }

    /// No batch waits for a `sync`.
    pub closed spec fn idle(&self) -> bool {
        self.st().buffered().len() == 0
    }

    pub proof fn lemma_idle(&self)
        ensures
            self.safe().len() == self.pgs().len(),
            self.idle() ==> self.safe() == self.pgs(),
    {
        if self.idle() {
            assert(self.recs() =~= self.st().synced());
        }
    }

    /// The device. Its `trace` is the past: every state it was in.
    pub closed spec fn dev(&self) -> DiskState {
        self.st().dev()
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
        self.st().lemma_dev();
    }

    pub proof fn lemma_count(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            sized(self.dev(), self.cap() as int, self.pgs().len() as int),
    {
        self.st().lemma_dev();
        self.st().lemma_count();
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        requires
            self.lent() is None,
        ensures
            r@ == self.dev(),
    {
        match self.store {
            Some(s) => s.into_dev(),
            None => vstd::pervasive::unreached(),
        }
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
        hide(rec);
        hide(file_ok);
        hide(covers);
        hide(redo);
        hide(trim);
        self.st().lemma_dev();
        self.st().lemma_file();
        self.st().lemma_quiet();
        assert(self.hist().last() == outcomes(self.dev().media));
        let s = trim(self.safe());
        assert forall|r: Option<Pgs>| #[trigger] self.hist().last().contains(r) implies r == Some(s) by {
            assert(after_crash(self.dev().media, r));
            let img = choose|img: Image| #[trigger] self.dev().media.crash_image(img) && rec(img, r);
            assert(only(s, s)(img));
        }
        lemma_possible(self.dev().media);
        let r = choose|r: Option<Pgs>| #[trigger] outcomes(self.dev().media).contains(r);
        assert(self.hist().last().contains(r));
    }

    /// The block of the device whose flag made the last batches durable.
    pub closed spec fn hinge(&self) -> int {
        self.st().hinge()
    }

    /// `x` differs from what was written there at most in the flag.
    pub closed spec fn unflagged(&self, x: Seq<u8>) -> bool {
        self.st().unflagged(x)
    }

    /// If the drive said that write was done and it was not, recovery finds what it would have found: the flag is in two places
    /// (`db_disk::log`), and the log does not seem to end early.
    ///
    /// **Only with two flushes a commit.** With one, a drive that says a write of the log was done and it was not leaves what a crash before that write leaves: the batches from there on
    /// are gone, those before them are all there, and `open` does not notice. If it is the write that lets in a new log, the state is that of the last checkpoint.
    pub proof fn lemma_lost(&self, img: Image, x: Seq<u8>)
        requires
            self.flushes() is Two,
            self.inv(),
            !self.dead(),
            whole(self.safe()),
            self.dev().media.crash_image(img),
            self.unflagged(x),
        ensures
            0 < self.hinge() < img.len(),
            forall|r: Option<Pgs>| #[trigger] rec(img.update(self.hinge(), x), r) ==> r == Some(trim(self.safe())),
    {
        self.st().lemma_file();
        self.st().lemma_lost(img, x);
    }

    /// A new volume on `dev` in which nothing is stored, with a log of `log` blocks for batches that flushes as `k` says. Nothing is promised about a
    /// crash before it returns.
    pub fn create(dev: D, log: u64, what: Content, k: Flushes) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.lent() is None
                &&& v.idle()
                &&& v.pgs().len() == pages_with(dev@.blocks(), log as nat)
                &&& v.cap() == log - 1 >= 4
                &&& v.flushes() == k
                &&& v.faulty() == dev@.faulty
                &&& steps(dev@, v.dev(), any())
            },
            r is Err ==> dev@.faulty || no_room(dev@.blocks(), log as nat) || dev@.blocks() > usize::MAX,
    {
        let n = dev.blocks();
        // the first commit of all, of up to three pages, must fit
        if log < 5 || log > MAX_LOG || n > usize::MAX as u64 {
            return Err(DbError::Full);
        }
        let b = parts(log);
        proof {
            lemma_parts_for(log as int);
        }
        if b >= n {
            return Err(DbError::Full);
        }
        let store = match Store::create(dev, b, what, k) {
            Ok(d) => d,
            Err(_) => return Err(DbError::Io),
        };
        proof {
            store.lemma_file();
        }
        let ghost c = Clean { pages: redo(store.file().pages, store.synced()), faulty: store.faulty() };
        let n = store.len();
        Ok(Vol { store: Some(store), left: Ghost(arbitrary()), n, over: Table::new(), cap: log - 1, flushes: k, cache: Cache::new(PAGES, Ghost(c)) })
    }

    /// Opens a volume, whatever is on the device. The log is written anew, and so durable from here on; pages it does not cover
    /// and that were in flight at the crash hold nothing until `settle`. If recovery is sure to succeed, or the device
    /// does not fail, what is found is what the crash could leave (`came_from`); and in the first case a crash meanwhile, or
    /// after this failed, has no outcome that one before could not.
    pub fn open(dev: D, known: bool) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            known ==> file_sure(dev@.media),
        ensures
            r matches Ok(v) ==> {
                &&& v.inv()
                &&& !v.dead()
                &&& v.lent() is None
                &&& v.idle()
                &&& v.faulty() == dev@.faulty
                &&& !dev@.faulty || file_sure(dev@.media) ==> v.came_from(dev@.media)
                &&& steps(dev@, v.dev(), any())
                &&& 2 <= v.cap() < dev@.blocks()
                &&& v.flushes() is One ==> may_be_one(dev@)
                &&& kind_found(dev@, file_sure(dev@.media), v.flushes(), v.since())
                &&& calls(dev@, v.dev()) <= open_calls(v.flushes(), v.cap() as int, dev@.blocks() as int)
                &&& file_sure(dev@.media) ==> unhurt(dev@, v.dev())
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& gave_up(dev@, e.dev@)
                &&& fair(e.why, dev@)
                &&& file_sure(dev@.media) ==> unhurt(dev@, e.dev@) && kind_kept(dev@, e.dev@)
                &&& dev@.faulty || !file_sure(dev@.media) || dev@.blocks() > usize::MAX
            },
    {
        hide(unhurt);
        hide(tame);
        hide(covers);
        hide(after_crash);
        hide(open_calls);
        let blocks = dev.blocks();
        let ghost d0 = dev@;
        let ghost m0 = d0.media;
        if blocks > usize::MAX as u64 {
            proof {
                lemma_steps_refl(d0, any());
                assert(unhurt(d0, d0)) by {
                    reveal(unhurt);
                }
                assert(kind_kept(d0, d0)) by {
                    reveal(always);
                }
            }
            return Err(NotOpened { why: Refused::TooBig, dev });
        }
        let (store, recs) = match Store::open(dev, known) {
            Ok(x) => x,
            Err((e, dev)) => {
                proof {
                    if file_sure(m0) {
                        lemma_opened(d0, dev@);
                    }
                }
                return Err(NotOpened { why: e, dev });
            },
        };
        let ghost trust = !d0.faulty || file_sure(m0);
        let v = Self::replayed(store, recs, Ghost(m0), Ghost(trust));
        proof {
            if file_sure(m0) {
                lemma_opened(d0, v.dev());
            }
        }
        Ok(v)
    }

    /// The volume of a store that was just opened, with the batches `recs` of its log over the file. `trust`: what was found a crash at `m` could leave.
    fn replayed(store: Store<D>, recs: Vec<Vec<u8>>, Ghost(m): Ghost<Media>, Ghost(trust): Ghost<bool>) -> (v: Self)
        requires
            store.inv(),
            !store.dead(),
            store.synced() == recs_of(recs@),
            store.buffered().len() == 0,
            covers(store.file(), store.synced()),
            store.dev().blocks() <= usize::MAX,
            trust ==> forall|t: Pgs| #[trigger] picks(store.file(), t) ==> after_crash(m, Some(trim(redo(t, store.synced())))),
        ensures
            v.inv(),
            !v.dead(),
            v.lent() is None,
            v.idle(),
            v.dev() == store.dev(),
            v.cap() == store.cap(),
            v.flushes() == store.flushes(),
            v.since() == store.since(),
            v.faulty() == store.faulty(),
            trust ==> v.came_from(m),
    {
        hide(after_crash);
        let count = store.len();
        proof {
            store.lemma_dev();
            store.lemma_file();
        }
        let over = replay(count as usize, recs);
        let cap = store.cap_exec();
        let flushes = store.flushes_exec();
        let ghost c = Clean { pages: redo(store.file().pages, store.synced()), faulty: store.faulty() };
        let ghost st = store;
        let v = Vol { store: Some(store), left: Ghost(arbitrary()), n: count, over, cap, flushes, cache: Cache::new(PAGES, Ghost(c)) };
        proof {
            v.lemma_new();
            if trust {
                v.lemma_opened_from(m);
            }
        }
        v
    }

    /// A volume on a store whose every batch is durable.
    proof fn lemma_new(&self)
        requires
            self.store is Some,
            self.st().inv(),
            !self.st().dead(),
            self.st().buffered().len() == 0,
            covers(self.st().file(), self.st().synced()),
            self.n == self.st().count() < usize::MAX,
            self.cap == self.st().cap(),
            self.flushes == self.st().flushes(),
            self.cap >= 2,
            self.over.inv(),
            paged(self.over@, self.st().count()),
            forall|b: int| 0 <= b < self.st().count() ==> #[trigger] at(self.over@, b) == top(self.st().synced(), b),
            self.over@.len() * ENTRY <= encode(self.st().synced()).len(),
            self.cache.clean() == (Clean { pages: redo(self.st().file().pages, self.st().synced()), faulty: self.st().faulty() }),
        ensures
            self.inv(),
            !self.dead(),
            self.idle(),
            self.lent() is None,
            self.faulty() == self.st().faulty(),
            self.recs() == self.st().synced(),
            self.dev() == self.st().dev(),
            self.cap() == self.st().cap(),
            self.flushes() == self.st().flushes(),
            self.since() == self.st().since(),
    {
        assert(self.recs() =~= self.st().synced());
    }

    /// What the store says of the pages it found, said of the volume.
    proof fn lemma_opened_from(&self, m: Media)
        requires
            self.st().inv(),
            !self.st().dead(),
            self.recs() == self.st().synced(),
            forall|u: Pgs| #[trigger] picks(self.st().file(), u) ==> after_crash(m, Some(trim(redo(u, self.st().synced())))),
        ensures
            self.came_from(m),
    {
        let st = self.st();
        st.lemma_file();
        assert forall|t: Pgs| #[trigger] self.picks(t) implies after_crash(m, Some(trim(t))) by {
            lemma_picked(st.file(), st.synced(), self.pgs(), t, m);
        }
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            n == self.pgs().len(),
            n < usize::MAX,
    {
        proof {
            self.st().lemma_dev();
        }
        self.n as usize
    }

    /// Page `p`; what is returned for a page never stored is not specified.
    pub fn read(&self, p: u64) -> (r: Result<Arc<Vec<u8>>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.pgs().len(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.pgs()[p as int] matches Some(x) ==> d@ == x),
            r matches Err(e) ==> e is Read || e is Corrupt || e is Busy,
            r matches Err(e) ==> e is Busy ==> self.lent() is Some,
            r matches Err(e) ==> e.blames(p),
            self.pgs()[p as int] is Some && r is Err ==> self.faulty() || self.lent() is Some,
    {
        proof {
            self.st().lemma_file();
            assert(at(self.over@, p as int) == top(self.recs(), p as int));
        }
        if let Some(d) = self.over.get(p) {
            return Ok(d.clone());
        }
        if let Some(d) = self.cache.get(p) {
            return Ok(d);
        }
        if self.is_lent() {
            return Err(DbError::Busy);
        }
        match self.here().read(p) {
            Ok(d) => {
                let d = Arc::new(d);
                self.cache.take(p, d.clone());
                Ok(d)
            },
            Err(e) => Err(read_failed(e)),
        }
    }

    /// Reads page `p`, which the log does not have, from the file.
    fn look(&self, p: u64) -> (r: Result<Vec<u8>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            p < self.pgs().len(),
            !self.over@.contains_key(p),
            self.lent() is None,
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.pgs()[p as int] matches Some(x) ==> d@ == x),
            r matches Ok(d) ==> self.faulty() || self.gives(p as int).contains(Some(d@)),
            r matches Err(e) ==> e is Read || e is Corrupt,
            r matches Err(e) ==> e.blames(p),
            self.pgs()[p as int] is Some && r is Err ==> self.faulty(),
    {
        proof {
            self.st().lemma_file();
            assert(at(self.over@, p as int) == top(self.recs(), p as int));
        }
        match self.here().read(p) {
            Ok(d) => Ok(d),
            Err(e) => Err(read_failed(e)),
        }
    }

    /// Reads pages `lo..hi` from the device, not from memory, and the tables that begin among them (that of `lo` too). `bad` are those
    /// that are not as they were committed. A page the log has is not looked at: its place in the file does not count, and a checkpoint
    /// writes it. The number is how many those are.
    pub fn check(&self, lo: u64, hi: u64) -> (r: (Vec<Damage>, u64, Ghost<Map<u64, Seq<u8>>>))
        requires
            self.inv(),
            !self.dead(),
            self.lent() is None,
            lo <= hi <= self.pgs().len(),
            stored_from(self.pgs(), lo as int, hi as int),
        ensures
            checked(self.pgs(), lo as int, hi as int, r.0@, r.2@),
            r.0@.len() > 0 ==> self.faulty(),
            r.1 <= hi - lo,
    {
        let mut bad: Vec<Damage> = Vec::new();
        let ghost mut got: Map<u64, Seq<u8>> = Map::empty();
        let mut p = lo;
        let mut logged: u64 = 0;
        proof {
            self.lemma_store_count();
        }
        while p < hi
            invariant
                lo <= p <= hi <= self.pgs().len(),
                self.pgs().len() == self.st().count(),
                self.inv(),
                !self.dead(),
                self.lent() is None,
                stored_from(self.pgs(), lo as int, hi as int),
                checked(self.pgs(), lo as int, p as int, bad@, got),
                bad@.len() > 0 ==> self.faulty(),
                logged <= p - lo,
            decreases hi - p,
        {
            let ghost (b0, g0) = (bad@, got);
            if p == lo || p % LOW == 0 {
                if let Err(e) = self.here().probe(p) {
                    bad.push(Damage { place: Place::Table(p / LOW * LOW), kind: harm(e) });
                }
            }
            if let Some(d) = self.over.get(p) {
                logged += 1;
                proof {
                    self.lemma_in_log(p);
                    got = got.insert(p, d@);
                }
            } else {
                match self.here().read(p) {
                    Ok(d) => {
                        proof {
                            self.lemma_in_file(p);
                            got = got.insert(p, d@);
                        }
                    },
                    Err(e) => {
                        proof {
                            self.lemma_in_file(p);
                        }
                        // one entry for a table, not one for each of its pages
                        if bad.len() == 0 || bad[bad.len() - 1].place != e.place {
                            bad.push(e);
                        }
                        assert(bad@.last().place.is_of(p));
                    },
                }
            }
            proof {
                lemma_checked_more(self.pgs(), lo as int, p as int, b0, g0, bad@, got);
            }
            p += 1;
        }
        (bad, logged, Ghost(got))
    }

    proof fn lemma_store_count(&self)
        requires
            self.inv(),
            !self.dead(),
            self.lent() is None,
        ensures
            self.pgs().len() == self.st().count(),
            self.st().inv(),
            !self.st().dead(),
    {
        self.st().lemma_file();
    }

    proof fn lemma_in_log(&self, p: u64)
        requires
            self.inv(),
            !self.dead(),
            self.over@.contains_key(p),
            p < self.pgs().len(),
        ensures
            self.pgs()[p as int] == Some(self.over@[p]),
    {
        self.st().lemma_file();
        assert(at(self.over@, p as int) == top(self.recs(), p as int));
    }

    /// The log's pages are what a read may give.
    proof fn lemma_warm(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            forall|k: u64| #[trigger] self.over@.contains_key(k) ==> self.cache.clean().ok(k, self.over@[k]),
    {
        self.st().lemma_file();
        assert forall|k: u64| #[trigger] self.over@.contains_key(k) implies self.cache.clean().ok(k, self.over@[k]) by {
            self.lemma_in_log(k);
        }
    }

    proof fn lemma_in_file(&self, p: u64)
        requires
            self.inv(),
            !self.dead(),
            !self.over@.contains_key(p),
            p < self.pgs().len(),
        ensures
            self.pgs()[p as int] == self.st().file().pages[p as int],
    {
        self.st().lemma_file();
        assert(at(self.over@, p as int) == top(self.recs(), p as int));
    }

    /// `lows` is all that a checkpoint must have read.
    pub closed spec fn gathered(&self, lows: Map<u64, Seq<u8>>) -> bool {
        self.st().ready_for(self.over@, lows)
    }

    /// Copies the log's pages into the file, then empties the log. It writes a page once, however often the log has it.
    fn checkpoint(&mut self, lows: Table) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            lows.inv(),
            old(self).gathered(lows@),
            !old(self).dead(),
            old(self).idle(),
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= checkpoint_calls(old(self).held(), old(self).cap()),
            r is Ok ==> final(self).queue() == 0 && final(self).free() == final(self).cap(),
            r is Ok ==> final(self).idle() && final(self).calm(old(self)),
            whole(old(self).pgs()) ==> atomic(old(self).hist(), final(self).hist(), trim(old(self).pgs()), trim(old(self).pgs())),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).cap == old(self).cap,
            final(self).flushes == old(self).flushes,
            final(self).since() == old(self).since(),
            final(self).faulty() == old(self).faulty(),
            r is Err ==> old(self).faulty(),
            r is Ok ==> !final(self).dead() && final(self).pgs() == old(self).pgs() && final(self).st().room() == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead(),
    {
        let ghost o = *self;
        proof {
            self.st().lemma_file();
            assert(self.recs() =~= self.st().synced());
        }
        let r = match &mut self.store {
            Some(s) => s.checkpoint(&self.over, lows),
            None => vstd::pervasive::unreached(),
        };
        if r.is_ok() {
            proof {
                o.lemma_warm();
            }
            warm(&self.cache, &mut self.over);
        }
        proof {
            self.lemma_emptied(&o, r is Ok);
        }
        match r {
            Ok(()) => Ok(()),
            Err(_) => Err(DbError::Io),
        }
    }

    /// This volume is `o` after a checkpoint, here or away, that did or did not work.
    proof fn lemma_emptied(&self, o: &Self, ok: bool)
        requires
            o.inv(),
            !o.dead(),
            o.idle(),
            self.lent() is None,
            o.st().emptied(&self.st(), o.held(), ok),
            self.n == o.n,
            self.cap == o.cap,
            self.flushes == o.flushes,
            self.cache == o.cache,
            ok ==> self.over.inv() && self.over@ == Map::<u64, Seq<u8>>::empty(),
        ensures
            self.inv(),
            steps(o.dev(), self.dev(), any()),
            calls(o.dev(), self.dev()) <= checkpoint_calls(o.held(), o.cap()),
            whole(o.pgs()) ==> atomic(o.hist(), self.hist(), trim(o.pgs()), trim(o.pgs())),
            self.pgs().len() == o.pgs().len(),
            self.faulty() == o.faulty(),
            self.cap() == o.cap(),
            self.flushes() == o.flushes(),
            self.since() == o.since(),
            self.dead() == !ok,
            ok ==> {
                &&& self.queue() == 0
                &&& self.free() == self.cap()
                &&& self.idle()
                &&& self.calm(o)
                &&& self.pgs() == o.pgs()
                &&& self.safe() == o.safe()
                &&& self.st().room() == self.cap
            },
            !ok ==> o.faulty(),
    {
        let s = o.pgs();
        o.st().lemma_file();
        assert(o.recs() =~= o.st().synced());
        self.st().lemma_dev();
        if whole(s) {
            lemma_step(o.dev(), self.dev(), trim(s), trim(s));
        }
        if ok {
            self.st().lemma_file();
            lemma_no_records(self.st().buffered());
            lemma_no_records(self.recs());
            assert(self.pgs() =~= s);
            assert(self.recs() =~= Seq::empty());
            self.lemma_idle();
            o.lemma_idle();
        }
    }

    /// The empty log has room for a batch of `n` pages.
    pub open spec fn takes(&self, n: nat) -> bool {
        takes(self.flushes(), self.cap(), n)
    }

    /// The most pages one batch can have, or a number near it.
    fn batch(&self) -> (n: usize)
        ensures
            n > 0 ==> self.takes(n as nat),
            self.cap() >= 2 ==> n > 0,
            n == batch_len(self.flushes(), self.cap()),
    {
        let c = if self.cap < 1_000_000 { self.cap } else { 1_000_000 };
        if c < 2 {
            return 0;
        }
        let l = self.flushes.load_exec() as u64;
        assert(2 * 3509 <= c * l <= 1_000_000 * 4076) by (nonlinear_arith)
            requires
                2 <= c <= 1_000_000,
                3509 <= l <= 4076,
        ;
        let n = (c * l - 4) / ENTRY as u64;
        proof {
            lemma_batch_len(l as int, c as int, n as int);
        }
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
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= settle_calls(old(self).flushes(), old(self).cap(), n as nat),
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
        let ghost mut k: int = 0;
        proof {
            self.lemma_dev();
            lemma_batches(0, 0, n as int, self.flushes(), self.cap());
        }
        while b < n
            invariant
                b <= n <= s.len(),
                self.inv(),
                !self.dead(),
                self.idle(),
                self.lent() is None,
                s == old(self).pgs(),
                some == some_to(s, n as int),
                all == (some && whole(s)),
                sees == (some || !old(self).faulty()),
                self.pgs().len() == s.len(),
                self.faulty() == old(self).faulty(),
                self.cap() == old(self).cap(),
                self.flushes() == old(self).flushes(),
                self.since() == old(self).since(),
                steps(old(self).dev(), self.dev(), any()),
                self.cap() >= 2,
                most == batch_len(self.flushes(), self.cap()),
                0 <= k,
                calls(old(self).dev(), self.dev()) <= k * batch_calls(self.cap()),
                k * most <= b || (k - 1) * most <= b == n,
                most > 0 ==> self.takes(most as nat),
                self.cap() >= 2 ==> most > 0,
                some ==> self.pgs() == s,
                sees ==> forall|m: Media| #[trigger] old(self).came_from(m) ==> self.came_from(m),
                all ==> atomic(old(self).hist(), self.hist(), trim(s), trim(s)),
                stored_to(self.pgs(), b as int),
                fills(s, self.pgs()),
            decreases n - b,
        {
            let mut ws: Vec<(u64, Arc<Vec<u8>>)> = Vec::new();
            let ghost dv = self.dev();
            let b0 = b;
            proof {
                lemma_batches(k, b as int, n as int, self.flushes(), self.cap());
            }
            while b < n && ws.len() < most
                invariant
                    b0 <= b <= n <= s.len(),
                    ws@.len() <= b - b0,
                    self.dev() == dv,
                    calls(old(self).dev(), dv) <= settle_calls(self.flushes(), self.cap(), n as nat),
                    self.inv(),
                    !self.dead(),
                    self.idle(),
                    self.lent() is None,
                    s == old(self).pgs(),
                    some == some_to(s, n as int),
                    all == (some && whole(s)),
                    sees == (some || !old(self).faulty()),
                    self.pgs().len() == s.len(),
                    self.faulty() == old(self).faulty(),
                    self.cap() == old(self).cap(),
                self.flushes() == old(self).flushes(),
                self.since() == old(self).since(),
                    steps(old(self).dev(), self.dev(), any()),
                    all ==> atomic(old(self).hist(), self.hist(), trim(s), trim(s)),
                    some ==> self.pgs() == s,
                    ws@.len() <= most,
                    stored_to(self.pgs(), b0 as int),
                    fills(s, self.pgs()),
                    self.read_as(ws@, b as int),
                    once(ws@),
                    forall|c: int| 0 <= c < b ==> (#[trigger] self.pgs()[c] matches Some(d) && d.len() == PAGE) || last_write(ws@, c) is Some,
                decreases n - b,
            {
                proof {
                    self.st().lemma_file();
                }
                if self.over.get(b as u64).is_none() {
                    let d = self.look(b as u64)?;
                    let ghost w0 = ws@;
                    ws.push((b as u64, Arc::new(d)));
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
                    lemma_takes(self.flushes(), ws@.len(), most as nat);
                    lemma_batch_calls(o.flushes(), o.cap(), ws@.len());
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
                proof {
                    assert((k + 1) * batch_calls(o.cap()) == k * batch_calls(o.cap()) + batch_calls(o.cap())) by (nonlinear_arith);
                    assert((k + 1) * most == k * most + most) by (nonlinear_arith);
                    k = k + 1;
                }
                r?;
            }
        }
        proof {
            lemma_batches(k, b as int, n as int, self.flushes(), self.cap());
        }
        Ok(())
    }

    /// `ws` are pages below `n` as they were read from the file.
    spec fn read_as(&self, ws: Seq<(u64, Arc<Vec<u8>>)>, n: int) -> bool {
        forall|j: int| 0 <= j < ws.len() ==> {
            let (b, d) = ((#[trigger] ws[j]).0 as int, ws[j].1@);
            &&& b < n
            &&& d.len() == PAGE
            &&& self.pgs()[b] matches Some(x) ==> x == d
            &&& self.pgs()[b] is None ==> self.faulty() || self.gives(b).contains(Some(d))
        }
    }

    proof fn lemma_read_as(&self, ws: Seq<(u64, Arc<Vec<u8>>)>, n: int)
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
    proof fn lemma_known(o: &Self, s: &Self, ws: Seq<(u64, Arc<Vec<u8>>)>, m: Media)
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
    pub fn commit(&mut self, ws: Vec<(u64, Arc<Vec<u8>>)>) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).idle(),
            once(ws@),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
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
            calls(old(self).dev(), final(self).dev()) <= room_calls(old(self).cap()) + sync_calls(old(self).flushes(), queued(ws@.len(), 0)),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == put_all(old(self).pgs(), ws@),
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
                ||| {
                    &&& e is Read || e is Corrupt
                    &&& old(self).faulty()
                    &&& !final(self).dead()
                    &&& final(self).pgs() == old(self).pgs()
                    &&& final(self).safe() == old(self).safe()
                    &&& final(self).dev() == old(self).dev()
                    &&& final(self).calm(old(self))
                    &&& final(self).queue() == old(self).queue()
                    &&& final(self).free() == old(self).free()
                }
            },
    {
        let ghost s = self.pgs();
        let ghost t = put_all(s, ws@);
        proof {
            self.lemma_idle();
            lemma_no_records(self.st().buffered());
            assert(self.queue() == 0);
        }
        let r = self.append(ws);
        let ghost o = *self;
        proof {
            if r is Err && whole(s) {
                lemma_either(old(self).hist(), self.hist(), trim(s), trim(s), trim(t));
            }
        }
        r?;
        proof {
            lemma_sync_more(o.flushes(), o.queue(), queued(ws@.len(), 0));
        }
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
    pub fn append(&mut self, ws: Vec<(u64, Arc<Vec<u8>>)>) -> (r: Result<bool, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            once(ws@),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).pgs().len() && ws@[j].1@.len() == PAGE,
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            whole(old(self).safe()) && whole(old(self).pgs()) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).safe()),
                trim(old(self).pgs()),
            ),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= append_calls(old(self).flushes(), ws@.len(), old(self).queue(), old(self).free(), old(self).cap()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
            r matches Ok(flushed) ==> {
                &&& !final(self).dead()
                &&& final(self).calm(old(self))
                &&& final(self).pgs() == put_all(old(self).pgs(), ws@)
                &&& flushed ==> final(self).safe() == old(self).pgs()
                &&& flushed ==> !stays(old(self).flushes(), ws@.len(), old(self).queue(), old(self).free())
                &&& final(self).queue() <= queued(ws@.len(), if flushed { 0 } else { old(self).queue() })
                &&& final(self).free() == if flushed { final(self).cap() as int } else { old(self).free() }
                &&& !flushed ==> final(self).safe() == old(self).safe() && final(self).dev() == old(self).dev()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| e is TooBig && *final(self) == *old(self) && !old(self).takes(ws@.len())
                ||| {
                    &&& e is Read || e is Corrupt
                    &&& old(self).faulty()
                    &&& !final(self).dead()
                    &&& final(self).pgs() == old(self).pgs()
                    &&& final(self).safe() == old(self).safe()
                    &&& final(self).dev() == old(self).dev()
                    &&& final(self).calm(old(self))
                    &&& final(self).queue() == old(self).queue()
                    &&& final(self).free() == old(self).free()
                }
            },
    {
        proof {
            lemma_steps_refl(self.dev(), any());
        }
        let n = ws.len();
        let ghost k = self.flushes;
        let l = self.flushes.load_exec() as u64;
        if n > MAX_BATCH || (4 + n as u64 * ENTRY as u64 + l - 1) / l > self.cap {
            return Err(DbError::TooBig);
        }
        let ghost count = self.st().count();
        proof {
            self.st().lemma_file();
        }
        let rec = record(&ws, &self.over, Ghost(count));
        let r = self.here_mut().append(rec.as_slice());
        proof {
            let q = encode(old(self).st().buffered()).len() + 4;
            lemma_blocks_more(k, (q + rec@.len()) as nat, (q + n * ENTRY) as nat);
        }
        if r.is_ok() {
            proof {
                assert(self.st().buffered() == old(self).st().buffered().push(rec@));
            }
            self.took(ws, Ghost(*old(self)), Ghost(rec@));
            return Ok(false);
        }
        proof {
            assert(self.st().buffered() == old(self).st().buffered());
            assert(self.recs() == old(self).recs());
            assert(self.inv() && !self.dead() && self.pgs() == old(self).pgs() && self.safe() == old(self).safe());
        }
        let lows = match self.here().gather(&self.over) {
            Ok(l) => l,
            Err(e) => return Err(read_failed(e)),
        };
        self.make_room(lows)?;
        let ghost o = *self;
        proof {
            assert(encode(Seq::<Seq<u8>>::empty()).len() == 0);
            assert(self.st().buffered() =~= Seq::empty());
            o.lemma_idle();
            self.st().lemma_file();
        }
        // the log is empty: what changed says nothing now
        let rec = record(&ws, &self.over, Ghost(count));
        proof {
            lemma_blocks(k, (4 + n * ENTRY) as nat);
            lemma_blocks_more(k, 4 + rec@.len(), (4 + n * ENTRY) as nat);
        }
        let r = self.here_mut().append(rec.as_slice());
        assert(r is Ok);
        self.took(ws, Ghost(o), Ghost(rec@));
        Ok(true)
    }

    /// Everything is durable and in the file, and the log empty.
    fn make_room(&mut self, lows: Table) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            lows.inv(),
            old(self).gathered(lows@),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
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
            final(self).flushes == old(self).flushes,
            final(self).since() == old(self).since(),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= sync_calls(old(self).flushes(), old(self).queue()) + room_calls(old(self).cap()),
            r is Ok ==> final(self).queue() == 0 && final(self).free() == final(self).cap(),
            final(self).faulty() == old(self).faulty(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs() && final(self).st().room()
                == final(self).cap,
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    {
        let r = self.sync();
        r?;
        let ghost o = *self;
        let r = self.checkpoint(lows);
        proof {
            o.lemma_held();
            lemma_steps_trans(old(self).dev(), o.dev(), self.dev(), any());
            if whole(old(self).safe()) && whole(o.pgs()) {
                lemma_atomic_trans(old(self).hist(), o.hist(), self.hist(), trim(old(self).safe()), trim(o.pgs()), trim(o.pgs()));
            }
        }
        r
    }

    /// What is in memory follows the log, which took the record of `ws` in state `o`.
    fn took(&mut self, ws: Vec<(u64, Arc<Vec<u8>>)>, Ghost(o): Ghost<Self>, Ghost(rec): Ghost<Seq<u8>>)
        requires
            o.inv(),
            !o.dead(),
            old(self).st().inv(),
            !old(self).st().dead(),
            old(self).st().dev() == o.st().dev(),
            old(self).st().cap() == o.st().cap(),
            old(self).st().count() == o.st().count(),
            old(self).st().file() == o.st().file(),
            old(self).st().synced() == o.st().synced(),
            old(self).st().buffered() == o.st().buffered().push(rec),
            old(self).over == o.over,
            old(self).cap == o.cap,
            old(self).flushes == o.flushes,
            old(self).st().flushes() == o.st().flushes(),
            old(self).st().since() == o.st().since(),
            old(self).n == o.n,
            old(self).cache == o.cache,
            records(rec, ws@, o.over@),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < o.pgs().len() && ws@[j].1@.len() == PAGE,
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            !final(self).dead(),
            final(self).dev() == o.dev(),
            final(self).queue() <= queued(ws@.len(), o.queue()),
            final(self).free() == old(self).st().room(),
            final(self).cap == o.cap,
            final(self).flushes == o.flushes,
            final(self).since() == o.since(),
            final(self).safe() == o.safe(),
            final(self).pgs() == put_all(o.pgs(), ws@),
            final(self).pgs().len() == o.pgs().len(),
            final(self).calm(&o),
            final(self).faulty() == o.faulty(),
    {
        let ghost rs = o.recs();
        proof {
            assert(self.recs() =~= rs.push(rec));
            self.st().lemma_file();
            assert forall|b: int| 0 <= b < o.st().count() implies #[trigger] top(rs.push(rec), b) == or(last_write(ws@, b), top(rs, b)) by {
                lemma_top_push(rs, rec, b);
                assert(at(o.over@, b) == top(rs, b));
                assert(rec_on(rec, b, at(o.over@, b)) == or(last_write(ws@, b), at(o.over@, b)));
            }
            assert(self.pgs() =~= put_all(o.pgs(), ws@));
            lemma_forget(o.pgs(), ws@, self.faulty());
            assert(rs.push(rec).drop_last() =~= rs);
        }
        let ghost k = ws@.len();
        self.cache.forget(&ws, Ghost(self.clean()));
        let ghost count = self.st().count();
        keep(&mut self.over, ws, Ghost(count));
        proof {
            assert(encode(self.recs()).len() == encode(rs).len() + 4 + rec.len());
            let b = o.st().buffered();
            assert(b.push(rec).drop_last() =~= b);
            assert(encode(b.push(rec)).len() == encode(b).len() + 4 + rec.len());
        }
    }

    /// Makes every batch durable. It costs nothing when all are.
    pub fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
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
            calls(old(self).dev(), final(self).dev()) <= sync_calls(old(self).flushes(), old(self).queue()),
            r is Ok ==> final(self).queue() == 0 && final(self).free() == old(self).free() - sync_blocks(old(self).flushes(), old(self).queue()),
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs(),
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
            old(self).idle() ==> r is Ok && final(self).dev() == old(self).dev(),
            forall|l: Map<u64, Seq<u8>>| old(self).gathered(l) ==> #[trigger] final(self).gathered(l),
    {
        match self.lend(false) {
            None => {
                proof {
                    lemma_steps_refl(self.dev(), any());
                    lemma_no_records(self.st().buffered());
                }
                Ok(())
            },
            Some(l) => {
                let ghost o = l;
                proof {
                    self.lemma_lent();
                }
                let mut l = l;
                let r = l.flush();
                self.land(l, r, Ghost(o));
                r
            },
        }
    }

    /// Lets go of the device for a flush, if any batch waits for one: reads of what is in memory go on, and nothing else that needs the
    /// device until `land`. If it may, and the log is nearly full, the flush empties it too, so that no commit has to.
    pub fn lend(&mut self, may: bool) -> (r: Option<Loan<D>>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            r is None ==> *final(self) == *old(self) && final(self).idle(),
            r matches Some(l) ==> l.inv() && final(self).lent() == Some(l) && l.dev() == final(self).dev() && (l.tidies() ==> may),
            final(self).inv(),
            final(self).like(old(self)),
    {
        if self.here().idle() {
            return None;
        }
        let ghost o = *self;
        // what is free once the batches that wait are written
        let (free, wait) = (self.here().free(), (self.here().waiting() / self.flushes.load_exec()) as u64);
        let over = if may && (free <= wait || free - wait <= self.cap / 4) {
            Some(self.over.share())
        } else {
            None
        };
        match self.store.take() {
            Some(store) => {
                let l = Loan { store, over, moved: false };
                self.left = Ghost(l);
                proof {
                    assert(self.recs() == o.recs());
                    lemma_top_covers(o.st());
                    reveal(Vol::out);
                }
                Some(l)
            },
            None => None,
        }
    }

    /// All that is said of a volume but whether it is lent.
    pub open spec fn like(&self, o: &Self) -> bool {
        &&& self.pgs() == o.pgs()
        &&& self.safe() == o.safe()
        &&& self.dev() == o.dev()
        &&& self.dead() == o.dead()
        &&& self.faulty() == o.faulty()
        &&& self.idle() == o.idle()
        &&& self.cap() == o.cap()
        &&& self.flushes() == o.flushes()
        &&& self.since() == o.since()
        &&& self.free() == o.free()
        &&& self.queue() == o.queue()
        &&& self.held() == o.held()
        &&& forall|b: int| #[trigger] self.gives(b) == o.gives(b)
        &&& forall|l: Map<u64, Seq<u8>>| #[trigger] self.gathered(l) == o.gathered(l)
    }

    /// The device is back, and every batch durable if the flush worked; and the log empty, if it emptied it.
    pub fn land(&mut self, l: Loan<D>, r: Result<(), DbError>, Ghost(from): Ghost<Loan<D>>)
        requires
            old(self).inv(),
            old(self).lent() == Some(from),
            from.flushed(&l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).pgs().len() == old(self).pgs().len(),
            whole(old(self).safe()) && whole(old(self).pgs()) ==> atomic(
                old(self).hist(),
                final(self).hist(),
                trim(old(self).safe()),
                trim(old(self).pgs()),
            ),
            r is Ok ==> final(self).calm(old(self)),
            r is Ok && !from.tidies() ==> forall|b: int| 0 <= b < old(self).pgs().len() ==> #[trigger] final(self).gives(b) == old(self).gives(b),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= flush_calls(old(self).flushes(), old(self).queue(), old(self).cap(), from.tidies()),
            r is Ok ==> {
                &&& final(self).queue() == 0
                &&& final(self).free() == old(self).free() - sync_blocks(old(self).flushes(), old(self).queue()) || from.tidies() && final(self).free()
                    == final(self).cap()
            },
            final(self).faulty() == old(self).faulty(),
            final(self).cap() == old(self).cap(),
            final(self).flushes() == old(self).flushes(),
            final(self).since() == old(self).since(),
            r is Ok ==> !final(self).dead() && final(self).idle() && final(self).pgs() == old(self).pgs(),
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
            !from.tidies() ==> forall|x: Map<u64, Seq<u8>>| old(self).gathered(x) ==> #[trigger] final(self).gathered(x),
    {
        let ghost o = *self;
        let ghost m = if l.moved {
            choose|m: Store<D>| #[trigger] from.store.flushed(&m, true) && m.emptied(&l.store, from.over->Some_0@.len(), r is Ok)
        } else {
            l.store
        };
        let ghost mid = Vol { store: Some(m), ..o };
        let ghost moved = l.moved;
        proof {
            reveal(Vol::out);
            mid.lemma_flushed(&o, moved || r is Ok);
            o.lemma_held();
            lemma_fewer_calls(o.held(), o.cap());
        }
        self.store = Some(l.store);
        if l.moved && r.is_ok() {
            proof {
                o.lemma_warm();
            }
            warm(&self.cache, &mut self.over);
        }
        proof {
            if moved {
                self.lemma_emptied(&mid, r is Ok);
                mid.lemma_idle();
                lemma_steps_trans(o.dev(), mid.dev(), self.dev(), any());
                if whole(o.safe()) && whole(o.pgs()) {
                    lemma_atomic_trans(o.hist(), mid.hist(), self.hist(), trim(o.safe()), trim(o.pgs()), trim(o.pgs()));
                }
            } else {
                assert(*self == mid);
            }
        }
    }

    /// This volume is `o` after a flush, here or away, that did or did not work.
    proof fn lemma_flushed(&self, o: &Self, ok: bool)
        requires
            o.inv(),
            !o.dead(),
            self.lent() is None,
            o.st().flushed(&self.st(), ok),
            self.n == o.n,
            self.cap == o.cap,
            self.flushes == o.flushes,
            self.cache == o.cache,
            self.over == o.over,
            !o.idle(),
        ensures
            self.inv(),
            self.pgs().len() == o.pgs().len(),
            whole(o.safe()) && whole(o.pgs()) ==> atomic(o.hist(), self.hist(), trim(o.safe()), trim(o.pgs())),
            steps(o.dev(), self.dev(), any()),
            calls(o.dev(), self.dev()) <= sync_calls(o.flushes(), o.queue()),
            self.faulty() == o.faulty(),
            self.flushes() == o.flushes(),
            self.since() == o.since(),
            self.dead() == !ok,
            !ok ==> o.faulty(),
            ok ==> {
                &&& self.queue() == 0
                &&& self.free() == o.free() - sync_blocks(o.flushes(), o.queue())
                &&& self.idle()
                &&& self.pgs() == o.pgs()
                &&& self.held() == o.held()
                &&& forall|b: int| 0 <= b < o.pgs().len() ==> #[trigger] self.gives(b) == o.gives(b)
            },
            forall|x: Map<u64, Seq<u8>>| o.gathered(x) ==> #[trigger] self.gathered(x),
    {
        lemma_no_records(o.st().buffered());
        let (a, b) = (o.st().synced(), o.recs());
        self.st().lemma_dev();
        o.st().lemma_file();
        lemma_top_covers(o.st());
        if whole(o.safe()) && whole(o.pgs()) {
            lemma_step(o.dev(), self.dev(), trim(o.safe()), trim(o.pgs()));
        }
        if ok {
            self.st().lemma_file();
            assert(self.recs() =~= b);
            assert(covers(self.st().file(), b));
        }
    }
}

/// What more records cover is covered.
proof fn lemma_top_covers<D: Disk>(s: Store<D>)
    requires
        s.inv(),
        !s.dead(),
        covers(s.file(), s.synced()),
    ensures
        covers(s.file(), s.synced() + s.buffered()),
{
    s.lemma_file();
    let (a, b, v) = (s.synced(), s.synced() + s.buffered(), s.file());
    assert forall|x: int| 0 <= x < v.pages.len() && #[trigger] top(b, x) is None && v.pages[x] is Some implies v.settled[x] by {
        lemma_top_more(a, s.buffered(), x);
    }
}

/// A log of `cap` blocks has at most as many pages, and fewer cost no more.
proof fn lemma_fewer_calls(n: nat, cap: nat)
    requires
        n <= cap,
    ensures
        checkpoint_calls(n, cap) <= room_calls(cap),
{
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
        lemma_rec_some(b.last(), x, top(a + b.drop_last(), x));
        assert((a + b.drop_last()).push(b.last()) =~= a + b);
    }
}

/// Reading the pages the log does not have, whichever they are, gives with it what a crash could have left.
proof fn lemma_picked(v: PagesView, rs: Records, s: Pgs, t: Pgs, m: Media)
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
        forall|u: Pgs| #[trigger] picks(v, u) ==> after_crash(m, Some(trim(redo(u, rs)))),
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

/// The log's record of a batch, where the log has `over` already.
fn record(ws: &Vec<(u64, Arc<Vec<u8>>)>, over: &Pages, Ghost(n): Ghost<nat>) -> (rec: Vec<u8>)
    requires
        ws@.len() <= MAX_BATCH,
        once(ws@),
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).1@.len() == PAGE,
        over.inv(),
        paged(over@, n),
    ensures
        records(rec@, ws@, over@),
{
    let ghost m = over@;
    let mut rec: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < ws.len()
        invariant
            i <= ws@.len() <= MAX_BATCH,
            once(ws@),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).1@.len() == PAGE,
            over.inv(),
            paged(over@, n),
            m == over@,
            ents(rec@),
            records(rec@, ws@.take(i as int), m),
        decreases ws@.len() - i,
    {
        let ghost (r0, w0) = (rec@, ws@.take(i as int));
        let id = ws[i].0;
        let was = match over.get(id) {
            Some(d) => Some(d.bytes()),
            None => None,
        };
        proof {
            let w1 = ws@.take(i + 1);
            assert(w1.drop_last() =~= w0);
            assert(w1.last() == ws@[i as int]);
            if last_write(w0, id as int) is Some {
                lemma_last_write(w0, id as int);
            }
            assert(rec_on(r0, id as int, at(m, id as int)) == at(m, id as int));
        }
        push_page(&mut rec, id, &ws[i].1, was);
        proof {
            let w1 = ws@.take(i + 1);
            assert forall|b: int| #[trigger] rec_on(rec@, b, at(m, b)) == or(last_write(w1, b), at(m, b)) by {
                assert(rec_on(r0, b, at(m, b)) == or(last_write(w0, b), at(m, b)));
            }
            assert(m.contains_key(id) ==> was is Some);
            assert(news(w1, m) == news(w0, m) + if m.contains_key(id) { 0nat } else { 1 });
            assert(rec@.len() <= w1.len() * ENTRY);
            assert(news(w1, m) * ENTRY <= rec@.len());
        }
        i += 1;
    }
    proof {
        assert(ws@.take(i as int) =~= ws@);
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
pub proof fn lemma_last_write(ws: Seq<(u64, Arc<Vec<u8>>)>, b: int)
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
pub open spec fn stays(k: Flushes, n: nat, queue: nat, free: int) -> bool {
    queued(n, queue) + k.load() <= usize::MAX && k.blocks(queued(n, queue)) <= free
}

/// Blocks a `sync` fills when `queue` bytes wait.
pub open spec fn sync_blocks(k: Flushes, queue: nat) -> nat {
    if queue == 0 {
        0
    } else {
        k.blocks(queue)
    }
}

/// The most writes and flushes a `sync` makes when `queue` bytes wait: their blocks and what ends them: four, with one flush a commit one.
pub open spec fn sync_calls(k: Flushes, queue: nat) -> nat {
    if queue == 0 {
        0
    } else {
        sync_blocks(k, queue) + k.ends()
    }
}

/// Those of a flush that may empty the log.
pub open spec fn flush_calls(k: Flushes, queue: nat, cap: nat, tidies: bool) -> nat {
    if tidies {
        sync_calls(k, queue) + room_calls(cap)
    } else {
        sync_calls(k, queue)
    }
}

/// The most writes and flushes an `append` of `n` pages makes when `free` of the log's `cap` blocks are not in use: none, but
/// when the log is full a `sync` and a checkpoint, which writes each page in the log once, and at most two blocks of tables for it.
pub open spec fn append_calls(k: Flushes, n: nat, queue: nat, free: int, cap: nat) -> nat {
    if stays(k, n, queue, free) {
        0
    } else {
        sync_calls(k, queue) + room_calls(cap)
    }
}

/// Those of a checkpoint. A log of `cap` blocks has no more pages.
pub open spec fn room_calls(cap: nat) -> nat {
    checkpoint_calls(cap, cap)
}

/// Pages in each batch of a `settle`.
pub open spec fn batch_len(k: Flushes, cap: nat) -> nat {
    let c = if cap < 1_000_000 { cap } else { 1_000_000 };
    if c < 2 {
        0
    } else {
        ((c * k.load() - 4) / ENTRY as int) as nat
    }
}

/// The most writes and flushes of the commit of one: the log is emptied, filled and flushed.
pub open spec fn batch_calls(cap: nat) -> nat {
    room_calls(cap) + cap + 4
}

/// Those of a `settle` of `n` pages: as many batches as that takes, and one that is not full.
pub open spec fn settle_calls(k: Flushes, cap: nat, n: nat) -> nat {
    ((n as int / batch_len(k, cap) as int + 1) * batch_calls(cap)) as nat
}

/// Those of an open that checks every page: beside `open_calls`, page 0 and then all in use are written through the log, so this grows with the file.
pub open spec fn checked_calls(k: Flushes, cap: int, blocks: int) -> int {
    open_calls(k, cap, blocks) + settle_calls(k, cap as nat, 1) + settle_calls(k, cap as nat, blocks as nat)
}

/// `gave_up`, for that open.
pub open spec fn gave_up_checked(a: DiskState, b: DiskState) -> bool {
    ||| calls(a, b) <= 8
    ||| exists|cap: int| 2 <= cap < a.blocks() && calls(a, b) <= #[trigger] checked_calls(Flushes::Two, cap, a.blocks() as int)
    ||| may_be_one(a) && exists|cap: int| 2 <= cap < a.blocks() && calls(a, b) <= #[trigger] checked_calls(Flushes::One, cap, a.blocks() as int)
}

/// Such an open from `a`, over the volume at `v` with a log of `cap` blocks, to `z`.
pub proof fn lemma_checked_calls(a: DiskState, v: DiskState, z: DiskState, k: Flushes, cap: nat, n: nat)
    requires
        k is One ==> may_be_one(a),
        2 <= cap < a.blocks(),
        n <= a.blocks(),
        calls(a, v) <= open_calls(k, cap as int, a.blocks() as int),
        calls(v, z) <= settle_calls(k, cap, 1) + settle_calls(k, cap, n),
    ensures
        calls(a, z) <= checked_calls(k, cap as int, a.blocks() as int),
        gave_up_checked(a, z),
{
    lemma_settle_calls(k, cap, n, a.blocks() as nat);
    assert(calls(a, z) <= checked_calls(k, cap as int, a.blocks() as int));
}

/// An open that did not get so far.
pub proof fn lemma_gave_up(a: DiskState, b: DiskState)
    requires
        gave_up(a, b),
    ensures
        gave_up_checked(a, b),
{
    assert forall|k: Flushes, cap: int| calls(a, b) <= #[trigger] open_calls(k, cap, a.blocks() as int) implies calls(a, b) <= checked_calls(
        k,
        cap,
        a.blocks() as int,
    ) by {}
}

/// So many pages fit in `c` blocks of `l` bytes.
proof fn lemma_batch_len(l: int, c: int, n: int)
    requires
        2 <= c <= 1_000_000,
        l == 4076 || l == 3509,
        n == (c * l - 4) / ENTRY as int,
    ensures
        1 <= n <= MAX_BATCH,
        (4 + n * ENTRY + l - 1) / l <= c,
{
    assert(1 <= n <= c && 4 + n * ENTRY <= c * l) by (nonlinear_arith)
        requires
            2 <= c,
            3509 <= l <= 4076,
            n == (c * l - 4) / ENTRY as int,
            ENTRY == 4104,
    ;
    assert((4 + n * ENTRY + l - 1) / l <= c) by (nonlinear_arith)
        requires
            4 + n * ENTRY <= c * l,
            0 < l,
    ;
}

/// `k` full batches and one more.
proof fn lemma_batches(k: int, b: int, n: int, f: Flushes, cap: nat)
    requires
        2 <= cap,
        0 <= k,
        0 <= b <= n,
        k * batch_len(f, cap) <= b || (k - 1) * batch_len(f, cap) <= b == n,
    ensures
        k * batch_calls(cap) <= settle_calls(f, cap, n as nat),
        b < n ==> (k + 1) * batch_calls(cap) <= settle_calls(f, cap, n as nat),
        batch_len(f, cap) > 0,
{
    let c = if cap < 1_000_000 { cap as int } else { 1_000_000 };
    let m = batch_len(f, cap) as int;
    let p = batch_calls(cap) as int;
    let l = f.load() as int;
    assert(c * l >= 4) by (nonlinear_arith)
        requires
            2 <= c,
            3509 <= l,
    ;
    lemma_batch_len(l, c, m);
    let q = n / m;
    assert(k <= q + 1 && (b < n && k * m <= b ==> k <= q)) by (nonlinear_arith)
        requires
            m > 0,
            0 <= b <= n,
            q == n / m,
            k * m <= b || (k - 1) * m <= b,
    ;
    assert(k * p <= (q + 1) * p) by (nonlinear_arith)
        requires
            k <= q + 1,
            0 <= p,
    ;
    if b < n {
        assert((k + 1) * p <= (q + 1) * p) by (nonlinear_arith)
            requires
                k <= q,
                0 <= p,
        ;
    }
}

/// Fewer pages take no more.
pub proof fn lemma_settle_calls(f: Flushes, cap: nat, a: nat, b: nat)
    requires
        2 <= cap,
        a <= b,
    ensures
        settle_calls(f, cap, a) <= settle_calls(f, cap, b),
{
    lemma_batches(0, 0, 0, f, cap);
    let (m, p) = (batch_len(f, cap) as int, batch_calls(cap) as int);
    let (x, y) = (a as int / m, b as int / m);
    assert(x <= y) by (nonlinear_arith)
        requires
            m > 0,
            a <= b,
            x == a as int / m,
            y == b as int / m,
    ;
    assert((x + 1) * p <= (y + 1) * p) by (nonlinear_arith)
        requires
            x <= y,
            0 <= p,
    ;
}

proof fn lemma_sync_more(k: Flushes, a: nat, b: nat)
    requires
        a <= b,
    ensures
        sync_calls(k, a) <= sync_calls(k, b),
{
    if a > 0 {
        lemma_blocks_more(k, a, b);
    }
}

/// What waits after one batch fits the log.
proof fn lemma_batch_calls(k: Flushes, cap: nat, n: nat)
    requires
        takes(k, cap, n),
    ensures
        room_calls(cap) + sync_calls(k, queued(n, 0)) <= batch_calls(cap),
{
    lemma_blocks(k, queued(n, 0));
}

/// A smaller batch costs no more.
pub proof fn lemma_append_calls(k: Flushes, n: nat, m: nat, queue: nat, free: int, cap: nat)
    requires
        n <= m,
    ensures
        append_calls(k, n, queue, free, cap) <= append_calls(k, m, queue, free, cap),
        queued(n, queue) <= queued(m, queue),
{
    assert(n * ENTRY <= m * ENTRY) by (nonlinear_arith)
        requires
            n <= m,
            ENTRY == 4104,
    ;
    lemma_blocks_more(k, queued(n, queue), queued(m, queue));
}

/// No bytes, no records.
proof fn lemma_no_records(rs: Records)
    ensures
        encode(rs).len() == 0 <==> rs.len() == 0,
{
    reveal_with_fuel(encode, 1);
}

/// An empty log of `cap` blocks has room for a batch of `n` pages.
pub open spec fn takes(k: Flushes, cap: nat, n: nat) -> bool {
    n <= MAX_BATCH && (4 + n * ENTRY + k.load() - 1) / k.load() as int <= cap
}

/// The smallest log takes three pages.
pub proof fn lemma_takes_few(k: Flushes, cap: nat, n: nat)
    requires
        4 <= cap,
        n <= 3,
    ensures
        takes(k, cap, n),
{
    let (x, l) = (4 + n * ENTRY + k.load() - 1, k.load() as int);
    assert(x / l <= 4) by (nonlinear_arith)
        requires
            x < 5 * l,
            0 < l,
    ;
}

/// A smaller batch takes no more room.
pub proof fn lemma_takes(k: Flushes, n: nat, m: nat)
    requires
        n <= m,
    ensures
        forall|cap: nat| #[trigger] takes(k, cap, m) ==> takes(k, cap, n),
{
    lemma_blocks(k, (4 + n * ENTRY) as nat);
    lemma_blocks(k, (4 + m * ENTRY) as nat);
    lemma_blocks_more(k, (4 + n * ENTRY) as nat, (4 + m * ENTRY) as nat);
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
proof fn lemma_forget(s: Pgs, ws: Seq<(u64, Arc<Vec<u8>>)>, faulty: bool)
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
proof fn lemma_room(t: Pages, n: nat)
    requires
        paged(t@, n),
        n < usize::MAX,
    ensures
        t@.len() < usize::MAX,
{
    lemma_fewer(t@, n);
}

/// The pages `over` go to the cache: they are as the file has them now.
fn warm(cache: &Cache, over: &mut Pages)
    requires
        old(over).inv(),
        forall|k: u64| #[trigger] old(over)@.contains_key(k) ==> cache.clean().ok(k, old(over)@[k]),
    ensures
        final(over).inv(),
        final(over)@ == Map::<u64, Seq<u8>>::empty(),
{
    let ghost m = over@;
    let mut ws = over.drain();
    while ws.len() > 0
        invariant
            forall|k: u64| #[trigger] m.contains_key(k) ==> cache.clean().ok(k, m[k]),
            forall|j: int| 0 <= j < ws@.len() ==> m.contains_key((#[trigger] ws@[j]).0) && m[ws@[j].0] == ws@[j].1@,
        decreases ws@.len(),
    {
        let ghost w0 = ws@;
        if let Some((k, d)) = ws.pop() {
            assert(w0[w0.len() - 1] == (k, d));
            cache.take(k, d);
        }
    }
}

/// The new page that an entry which says `x` puts where `was` is; `None` if it changes nothing.
fn becoming(was: Option<&Arc<Vec<u8>>>, x: &[u8]) -> (r: Option<Vec<u8>>)
    requires
        was matches Some(d) ==> d@.len() == PAGE,
    ensures
        r matches Some(d) ==> d@.len() == PAGE && (was is Some || x@.len() == PAGE),
        ({
            let w = match was {
                Some(d) => Some(d@),
                None => None,
            };
            becomes(w, x@) == match r {
                Some(d) => Some(d@),
                None => w,
            }
        }),
{
    if x.len() == PAGE {
        let mut d: Vec<u8> = Vec::with_capacity(PAGE);
        d.extend_from_slice(x);
        assert(d@ =~= x@);
        return Some(d);
    }
    if let Some(w) = was {
        return apply(w.bytes(), x);
    }
    None
}

/// Does the records over, in order; an entry for a page not among the `n` of the volume is passed over.
fn replay(n: usize, recs: Vec<Vec<u8>>) -> (r: Pages)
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
        while r.len() - j >= HEAD
            invariant
                j <= r@.len(),
                n < usize::MAX,
                over.inv(),
                paged(over@, n as nat),
                forall|b: int| 0 <= b < n ==> #[trigger] rec_on(r@.skip(j as int), b, at(over@, b)) == rec_on(r@, b, top(was, b)),
                over@.len() * ENTRY <= encode(was).len() + j,
            ensures
                !starts(r@.skip(j as int)),
            decreases r@.len() - j,
        {
            let ghost e = r@.skip(j as int);
            let (lo, hi, l) = (read_le32(r.as_slice(), j), read_le32(r.as_slice(), j + 4), read_le32(r.as_slice(), j + 8));
            proof {
                lemma_word(lo);
                lemma_word(hi);
                lemma_word(l);
                assert(e.subrange(0, 4) =~= r@.subrange(j as int, j + 4));
                assert(e.subrange(4, 8) =~= r@.subrange(j + 4, j + 8));
                assert(e.subrange(8, 12) =~= r@.subrange(j + 8, j + 12));
                lemma_room(over, n as nat);
            }
            if r.len() - j - HEAD < l as usize {
                break;
            }
            let next = j + HEAD + l as usize;
            proof {
                assert(e.skip(ent_len(e)) =~= r@.skip(next as int));
                assert(e.subrange(HEAD as int, ent_len(e)) =~= r@.subrange(j + HEAD, next as int));
            }
            let id = lo as u64 + 0x1_0000_0000 * hi as u64;
            let ghost o = over@;
            if id < n as u64 {
                let x = vstd::slice::slice_subrange(r.as_slice(), j + HEAD, next);
                let d = becoming(over.get(id), x);
                if let Some(d) = d {
                    over.set(id, Arc::new(d));
                }
            }
            proof {
                assert forall|b: int| 0 <= b < n implies #[trigger] rec_on(r@.skip(next as int), b, at(over@, b)) == rec_on(r@, b, top(was, b)) by {
                    assert(rec_on(e, b, at(o, b)) == rec_on(r@, b, top(was, b)));
                    assert(at(over@, b) == ent_on(e, b, at(o, b)));
                }
            }
            j = next;
        }
        proof {
            assert(rs.take(i + 1).drop_last() =~= was);
            assert(rs.take(i + 1).last() == r@);
            assert forall|b: int| 0 <= b < n implies #[trigger] at(over@, b) == top(rs.take(i + 1), b) by {
                assert(rec_on(r@.skip(j as int), b, at(over@, b)) == at(over@, b));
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
fn keep(over: &mut Pages, ws: Vec<(u64, Arc<Vec<u8>>)>, Ghost(n): Ghost<nat>)
    requires
        n < usize::MAX,
        old(over).inv(),
        paged(old(over)@, n),
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < n && ws@[j].1@.len() == PAGE,
    ensures
        final(over).inv(),
        paged(final(over)@, n),
        forall|b: int| 0 <= b < n ==> #[trigger] at(final(over)@, b) == or(last_write(ws@, b), at(old(over)@, b)),
        final(over)@.len() <= old(over)@.len() + news(ws@, old(over)@),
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
            over@.len() <= old(over)@.len() + news(w0.take(i as int), old(over)@),
            forall|j: int| i <= j < m ==> #[trigger] ws@[j] == w0[j],
            forall|j: int| 0 <= j < m ==> (#[trigger] w0[j]).0 < n && w0[j].1@.len() == PAGE,
            forall|b: int| 0 <= b < n ==> #[trigger] at(over@, b) == or(last_write(w0.take(i as int), b), at(old(over)@, b)),
        decreases m - i,
    {
        let x: (u64, Arc<Vec<u8>>) = (ws[i].0, ws[i].1.clone());
        proof {
            assert(x == w0[i as int]);
            assert(w0.take(i + 1).drop_last() =~= w0.take(i as int));
            assert(w0.take(i + 1).last() == w0[i as int]);
            lemma_room(*over, n);
            if old(over)@.contains_key(x.0) {
                assert(at(over@, x.0 as int) == or(last_write(w0.take(i as int), x.0 as int), at(old(over)@, x.0 as int)));
                assert(over@.insert(x.0, x.1@).dom() =~= over@.dom());
            }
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

} // verus!
