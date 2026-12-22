//! A SQL database for many threads. `Many` can be copied and sent. A `Session` is a connection that one thread at a time uses; its calls run one after the other with
//! those of all other sessions, as `Sql::run` says. A `Reader` is a snapshot: any number of threads ask it any number of statements that only read, beside each other and
//! beside the sessions: the lock is taken for each access to the store, not for the statement, so a long SELECT holds nobody up. What a reader sees is all that had
//! committed when it began, whatever commits later.
//!
//! A COMMIT need not wait for the drive alone: `run_lazy` answers before what it did is there, `depart`, `Flight::flush` and `Flight::land` put there all that has committed, and the lock
//! is free during the flush, which is what takes long. Meanwhile readers go on with what is in memory. `Told::safe` says how much is on the drive.
//!
//! What a client learns for good is in the `Told` of each handle: see `told`. `close` gives the `Sql` back, whose log goes on from every `Told`, and `Sql::theorem` says what
//! a crash leaves of it.
//!
//! Dropping a handle without `end` leaves its connection taken, and its snapshot in memory: Verus allows no lock in `Drop`, and `db-guard` has the wrappers. The lock spins, so there is
//! a `Gate`, which the wrapper implements with one that sleeps. Nothing proved rests on it.
use super::copy::SqlSnap;
use super::told::*;
use super::*;
use crate::api::{read_error, Error};
use crate::copy::*;
#[cfg(verus_only)]
use crate::sql::lemma_chunk;
#[cfg(verus_only)]
use crate::sqllives::acknowledged;
#[cfg(verus_only)]
use core::cmp::Ordering;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_query::map::{is_least_from, is_run, key_view};
use db_query::map::{OrderedMap, Rows};
#[cfg(verus_only)]
use db_query::store::ready;
#[cfg(verus_only)]
use db_txn::batch::val_view;
#[cfg(verus_only)]
use dbspec::serial::lookup;
use dbpager::vol::Loan;
use std::sync::Arc;
#[allow(unused_imports)]
use vstd::resource::map::*;
#[allow(unused_imports)]
use vstd::resource::Loc;
use vstd::rwlock::*;

verus! {

/// Where threads wait for the lock: `enter` and `leave` around a read, any number at once, `enter_alone` and `leave_alone` around everything else. `false`: nobody may go there any more.
/// With `home` it should wait for the device too, which is out from `away` to `back`; both are called by who is alone. A gate that does not has more calls answered with `Busy`.
pub trait Gate {
    fn enter(&self, home: bool) -> bool;

    fn leave(&self);

    fn enter_alone(&self, home: bool) -> bool;

    fn leave_alone(&self);

    fn away(&self);

    /// `ok`: the flush went well.
    fn back(&self, ok: bool);

    /// Asked by a call that is alone and left something that is not on the drive: whether it should `depart` right away. If so its caller has the flight and must land it.
    fn lead(&self) -> bool;
}

/// A connection that nobody has.
struct Free {
    c: usize,
    tok: Tracked<GhostPointsTo<int, Mode>>,
}

pub struct Core<D: Disk> {
    /// `None` after `close`.
    sql: Option<Sql<D>>,
    free: Vec<Free>,
    books: Tracked<Pages>,
    air: Tracked<GhostMapAuth<int, Loan<D>>>,
}

/// What `Core::air` says when `l` is lent.
spec fn aloft<D: Disk>(l: Option<Loan<D>>) -> Map<int, Loan<D>> {
    match l {
        Some(x) => map![0int => x],
        None => Map::empty(),
    }
}

/// Each handle is right about its connection.
spec fn known<D: Disk>(s: Sql<D>, m: Map<int, Mode>) -> bool {
    forall|c: int| #[trigger] m.contains_key(c) ==> 0 <= c < s.conns() && s.mode(c) == m[c]
}

spec fn right<D: Disk>(id: Id, s: Sql<D>, b: Pages) -> bool {
    &&& s.sound()
    &&& s.db().faulty() == id.faulty
    &&& b.say(id, s.log())
    &&& b.n <= acknowledged(&s).len()
    &&& known(s, b.modes@)
}

spec fn unused(id: Id, f: Free) -> bool {
    f.tok@.id() == id.modes && f.tok@.key() == f.c && f.tok@.value() is Idle
}

impl<D: Disk> RwLockPredicate<Core<D>> for Id {
    closed spec fn inv(self, c: Core<D>) -> bool {
        &&& c.sql matches Some(s) ==> right(self, s, c.books@) && c.air@.id() == self.air && c.air@@ == aloft(s.lent())
        &&& forall|i: int| 0 <= i < c.free@.len() ==> unused(self, #[trigger] c.free@[i])
    }
}

/// Why a reader has no answer.
#[derive(Debug)]
pub enum Refused {
    /// The statement's own error.
    Sql(SqlErr),
    /// The device failed.
    Store(DbError),
    /// It is no statement that only reads.
    ReadOnly,
    /// It needed the device, which was out for a flush: ask again. With a `Gate` that waits it never comes.
    Busy,
    /// The database was closed, or its device failed in a commit.
    Closed,
}

/// Of `Many::bin`: connections that were given back without waiting for the lock. The next call that is alone and finds them (`Many::tidy`) ends what they have open.
pub ghost struct Modes(Loc);

impl RwLockPredicate<Vec<Free>> for Modes {
    closed spec fn inv(self, v: Vec<Free>) -> bool {
        forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).of(self.0)
    }
}

impl Free {
    spec fn of(self, modes: Loc) -> bool {
        self.tok@.id() == modes && self.tok@.key() == self.c
    }
}

/// One SQL database for any number of threads.
pub struct Many<D: Disk, G> {
    lock: Arc<RwLock<Core<D>, Id>>,
    bin: Arc<RwLock<Vec<Free>, Modes>>,
    gate: Arc<G>,
    /// The log when it was shared.
    start: Tracked<Told>,
}

/// What a connection knows: its mode, and the log up to its last call.
tracked struct Knows {
    tok: GhostPointsTo<int, Mode>,
    told: Told,
}

/// A connection.
pub struct Session<D: Disk, G> {
    of: Many<D, G>,
    c: usize,
    knows: Tracked<Knows>,
    /// Whether the open transaction may see something that is not on the drive yet.
    late: bool,
    idle: bool,
}

/// A snapshot.
pub struct Reader<D: Disk, G> {
    of: Many<D, G>,
    snap: SqlSnap,
    tok: Tracked<GhostPointsTo<int, Mode>>,
    told: Tracked<Told>,
    /// Whether something it sees may not be on the drive yet.
    late: bool,
}

/// What `depart` found.
pub enum Departed<D: Disk, G> {
    /// All is on the drive already.
    Done(Tracked<Told>),
    /// To be flushed, and then landed.
    Out(Flight<D, G>),
}

/// The device, out of its database for a flush.
pub struct Flight<D: Disk, G> {
    of: Many<D, G>,
    loan: Loan<D>,
    from: Ghost<Loan<D>>,
    tok: Tracked<GhostPointsTo<int, Loan<D>>>,
    /// How the flush went.
    done: Option<Result<(), DbError>>,
    /// The log when it left.
    told: Tracked<Told>,
}

impl<D: Disk> Sql<D> {
    fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    {
        self.db.is_lent()
    }

    fn is_dead(&self) -> (r: bool)
        requires
            self.sound(),
        ensures
            r == self.dead(),
    {
        self.db.is_dead()
    }

    fn at_rest(&self, c: usize) -> (r: bool)
        ensures
            r ==> self.mode(c as int) is Idle,
    {
        c < self.conns.len() && matches!(self.conns[c].state, State::Idle)
    }

    /// The store's number of the transaction that connection `c` has open.
    fn open_txn(&self, c: usize) -> (r: Option<u64>)
        ensures
            r is Some ==> self.mode(c as int) is Open,
    {
        if c < self.conns.len() {
            if let State::Open(t) = self.conns[c].state {
                return Some(t);
            }
        }
        None
    }

    /// Ends what connection `c` has open, and its limit is a new one's.
    fn leave(&mut self, c: usize)
        requires
            old(self).sound(),
            c < old(self).conns(),
        ensures
            final(self).sound(),
            Self::calm(old(self), final(self)),
            final(self).conns() == old(self).conns(),
            forall|i: int| 0 <= i < old(self).conns() && i != c ==> #[trigger] final(self).mode(i) == old(self).mode(i),
            final(self).mode(c as int) is Idle,
            final(self).tables() == old(self).tables(),
            grows(old(self).log(), final(self).log()),
            final(self).log().done == old(self).log().done,
    {
        match self.conns[c].state {
            State::Idle => {},
            State::Open(t) => self.give_up(c, t, State::Idle),
            State::Failed => self.reset(c),
        }
        let ghost m = *self;
        let _ = self.set_limit(c, LIMIT);
        proof {
            assert(m.mode(c as int) is Idle);
        }
    }

    /// A reader's connection has its snapshot.
    proof fn lemma_sees(&self, c: int, m: KvMap)
        requires
            self.sound(),
            0 <= c < self.conns(),
            self.mode(c) matches Mode::Open { sees, .. } && sees == rel(m),
            is_rel(m),
        ensures
            self.conns@[c].state matches State::Open(t) && self.db.active(t as nat) && self.db.seen(t as nat) == m,
            self.db.inv(),
            self.db.lent() == self.lent(),
    {
        assert(conn_ok(&self.db, self.log@, self.conns@[c]));
        if let State::Open(t) = self.conns@[c].state {
            lemma_same_map(self.db.seen(t as nat), m);
        }
    }
}

/// What no crash takes back stays so.
proof fn lemma_safe<D: Disk>(a: &Sql<D>, b: &Sql<D>, lazy: bool)
    requires
        a.sound(),
        b.sound(),
        !a.dead(),
        Sql::later(a, b, lazy),
        Sql::one_more(a, b),
    ensures
        acknowledged(a).len() <= acknowledged(b).len(),
        !b.dead() && !lazy && b.log().done != a.log().done ==> acknowledged(b).len() == b.log().done.len(),
{
    a.theorem();
    b.theorem();
}

/// Evidence of all there is, and of what is on the drive.
proof fn vouch<D: Disk>(tracked bk: &mut Pages, id: Id, s: Sql<D>) -> (tracked r: Told)
    requires
        right(id, s, *old(bk)),
    ensures
        right(id, s, *final(bk)),
        final(bk).modes == old(bk).modes,
        final(bk).entries() == old(bk).entries(),
        r.id() == id,
        r.log() == s.log(),
        r.tables() == s.tables(),
        r.safe() == acknowledged(&s).len(),
        r.entries() == old(bk).entries(),
        forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(old(bk).entries()) ==> r.follows(p),
{
    s.theorem();
    bk.secure(id, s.log(), acknowledged(&s).len());
    bk.told(id, s.log(), s.tables())
}

/// Everything a handle needs back after a call that took connection `c` from the mode in its token to the one in `b`.
proof fn booked<D: Disk>(tracked bk: &mut Pages, tracked tok: &mut GhostPointsTo<int, Mode>, id: Id, a: Sql<D>, b: Sql<D>) -> (tracked r: Told)
    requires
        right(id, a, *old(bk)),
        old(tok).id() == id.modes,
        b.sound(),
        acknowledged(&a).len() <= acknowledged(&b).len(),
        b.db().faulty() == a.db().faulty(),
        b.conns() == a.conns(),
        forall|i: int| 0 <= i < a.conns() && i != old(tok).key() ==> #[trigger] b.mode(i) == a.mode(i),
        grows(a.log(), b.log()),
    ensures
        right(id, b, *final(bk)),
        old(bk).entries().is_prefix_of(final(bk).entries()),
        final(tok).id() == id.modes,
        final(tok).key() == old(tok).key(),
        final(tok).value() == b.mode(old(tok).key()),
        r.id() == id,
        r.log() == b.log(),
        r.tables() == b.tables(),
        r.safe() == acknowledged(&b).len(),
        forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(old(bk).entries()) ==> r.follows(p),
{
    let c = tok.key();
    tok.agree(&bk.modes);
    b.theorem();
    bk.tell(id, a.log(), b.log());
    let e = bk.entries();
    let before = bk.modes@;
    tok.update(&mut bk.modes, b.mode(c));
    assert(known(b, bk.modes@)) by {
        assert forall|i: int| #[trigger] bk.modes@.contains_key(i) implies 0 <= i < b.conns() && b.mode(i) == bk.modes@[i] by {
            assert(before.contains_key(i));
        }
    }
    let tracked r = vouch(bk, id, b);
    assert forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(old(bk).entries()) implies r.follows(p) by {
        assert(p.entries().is_prefix_of(e));
    }
    r
}

/// A connection for a new handle.
fn seat<D: Disk>(s: &mut Sql<D>, free: &mut Vec<Free>, books: &mut Tracked<Pages>, Ghost(id): Ghost<Id>) -> (r: Free)
    requires
        right(id, *old(s), old(books)@),
        forall|i: int| 0 <= i < old(free)@.len() ==> unused(id, #[trigger] old(free)@[i]),
    ensures
        right(id, *final(s), final(books)@),
        forall|i: int| 0 <= i < final(free)@.len() ==> unused(id, #[trigger] final(free)@[i]),
        unused(id, r),
        final(s).log() == old(s).log(),
        final(s).tables() == old(s).tables(),
        Sql::calm(old(s), final(s)),
        final(books)@.entries() == old(books)@.entries(),
{
    if let Some(f) = free.pop() {
        return f;
    }
    let ghost a = *s;
    let c = s.connect();
    let tracked tok;
    proof {
        let before = books@.modes@;
        if before.contains_key(c as int) {
            assert(0 <= c < a.conns());
        }
        tok = books.borrow_mut().modes.insert(c as int, s.mode(c as int));
        assert forall|i: int| #[trigger] books@.modes@.contains_key(i) implies 0 <= i < s.conns() && s.mode(i) == books@.modes@[i] by {
            if i != c {
                assert(before.contains_key(i));
            }
        }
    }
    Free { c, tok: Tracked(tok) }
}

/// What a `Reader` is made of.
struct Look {
    snap: SqlSnap,
    tok: Tracked<GhostPointsTo<int, Mode>>,
    told: Tracked<Told>,
    late: bool,
}

/// A snapshot of all that has committed.
fn look_on<D: Disk>(s: &mut Sql<D>, free: &mut Vec<Free>, books: &mut Tracked<Pages>, Ghost(id): Ghost<Id>) -> (r: Result<Look, Fail>)
    requires
        right(id, *old(s), old(books)@),
        forall|i: int| 0 <= i < old(free)@.len() ==> unused(id, #[trigger] old(free)@[i]),
    ensures
        right(id, *final(s), final(books)@),
        forall|i: int| 0 <= i < final(free)@.len() ==> unused(id, #[trigger] final(free)@[i]),
        final(s).lent() == old(s).lent(),
        old(books)@.entries().is_prefix_of(final(books)@.entries()),
        r matches Ok(x) ==> {
            &&& x.tok@.id() == id.modes
            &&& x.tok@.key() == x.snap.conn()
            &&& x.tok@.value() matches Mode::Open { sees, .. } && sees == x.snap.tables()
            &&& x.told@.id() == id
            &&& x.told@.tables() == x.snap.tables()
            &&& !x.late ==> x.told@.all_safe()
            &&& forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(old(books)@.entries()) ==> x.told@.follows(p)
        },
        r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Full),
{
    let mut f = seat(s, free, books, Ghost(id));
    let ghost a = *s;
    proof {
        f.tok.borrow().agree(&books.borrow().modes);
    }
    let r = SqlSnap::begin(s, f.c);
    let late = s.is_late();
    let tracked told;
    proof {
        told = booked(books.borrow_mut(), f.tok.borrow_mut(), id, a, *s);
        s.theorem();
    }
    match r {
        Ok(snap) => Ok(Look { snap, tok: f.tok, told: Tracked(told), late }),
        Err(e) => {
            free.push(f);
            Err(e)
        },
    }
}

impl<D: Disk, G> Clone for Many<D, G> {
    fn clone(&self) -> (r: Self)
        ensures
            r.id() == self.id(),
    {
        proof {
            use_type_invariant(self);
        }
        Many { lock: self.lock.clone(), bin: self.bin.clone(), gate: self.gate.clone(), start: Tracked(self.start.borrow().duplicate()) }
    }
}

impl<D: Disk, G> Many<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.start@.id() == self.lock.pred() && self.bin.pred() == Modes(self.lock.pred().modes)
    }

    /// Which database it is.
    pub closed spec fn id(&self) -> Id {
        self.lock.pred()
    }

    /// What a call finds that is not told what others did: a database in order, whose log goes on from the one that was shared.
    pub open spec fn once(&self, s: Sql<D>) -> bool {
        s.sound() && s.db().faulty() == self.id().faulty && grows(self.id().start, s.log())
    }
}

impl<D: Disk, G: Gate> Many<D, G> {
    pub fn new(sql: Sql<D>, gate: G) -> (r: Self)
        requires
            sql.inv(),
        ensures
            r.id().start == sql.log(),
            r.id().faulty == sql.db().faulty(),
    {
        let tracked mut b;
        let tracked start;
        let tracked air;
        let ghost id: Id;
        proof {
            let tracked (g, _e) = GhostMapAuth::<int, Loan<D>>::new(Map::empty());
            air = g;
            let tracked (x, y) = Pages::new(sql.log(), sql.db().faulty(), air.id());
            b = x;
            id = y@;
            start = vouch(&mut b, id, sql);
        }
        let lock = RwLock::new(Core { sql: Some(sql), free: Vec::new(), books: Tracked(b), air: Tracked(air) }, Ghost(id));
        let bin = RwLock::new(Vec::new(), Ghost(Modes(id.modes)));
        Many { lock: Arc::new(lock), bin: Arc::new(bin), gate: Arc::new(gate), start: Tracked(start) }
    }

    /// A new connection.
    pub fn session(&self) -> (r: Result<Session<D, G>, Fail>)
        ensures
            r matches Ok(x) ==> x.id() == self.id() && x.mode() is Idle,
            r matches Err(e) ==> e is Closed,
    {
        if !self.gate.enter_alone(false) {
            return Err(Fail::Closed);
        }
        let (mut core, h) = self.lock.acquire_write();
        let ghost id = self.id();
        let r = match core.sql.take() {
            None => Err(Fail::Closed),
            Some(mut s) => {
                let f = seat(&mut s, &mut core.free, &mut core.books, Ghost(id));
                let tracked told;
                proof {
                    told = vouch(core.books.borrow_mut(), id, s);
                }
                core.sql = Some(s);
                let tracked knows;
                proof {
                    knows = Knows { tok: f.tok.get(), told };
                }
                Ok(Session { of: self.clone(), c: f.c, knows: Tracked(knows), late: false, idle: true })
            },
        };
        h.release_write(core);
        self.gate.leave_alone();
        r
    }

    /// A snapshot of all that has committed.
    pub fn reader(&self) -> (r: Result<Reader<D, G>, Fail>)
        ensures
            r matches Ok(x) ==> x.id() == self.id() && x.tables() == x.told().tables(),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Full),
    {
        self.reader_after(&self.start)
    }

    /// A snapshot of all that has committed; and, if `p` is of this database, of all that is in `p` at least.
    pub fn reader_after(&self, p: &Tracked<Told>) -> (r: Result<Reader<D, G>, Fail>)
        ensures
            r matches Ok(x) ==> x.id() == self.id() && x.tables() == x.told().tables() && (p@.id() == self.id() ==> x.told().follows(p@)),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Full),
    {
        if !self.gate.enter_alone(false) {
            return Err(Fail::Closed);
        }
        let (mut core, h) = self.lock.acquire_write();
        let ghost id = self.id();
        let r = match core.sql.take() {
            None => Err(Fail::Closed),
            Some(mut s) => {
                proof {
                    if p@.id() == id {
                        core.books.borrow().lemma_knows(p.borrow(), id, s.log());
                    }
                }
                let r = look_on(&mut s, &mut core.free, &mut core.books, Ghost(id));
                core.sql = Some(s);
                match r {
                    Ok(x) => Ok(Reader { of: self.clone(), snap: x.snap, tok: x.tok, told: x.told, late: x.late }),
                    Err(e) => Err(e),
                }
            },
        };
        h.release_write(core);
        self.gate.leave_alone();
        r
    }

    /// One step of a scrub (`Sql::check`), beside whoever reads. `None`: closed, or its device failed; or is out for a flush, if the `Gate` does not wait.
    pub fn check(&self, from: u64, n: u64) -> (r: Option<Scrub>)
        ensures
            r matches Some(x) ==> (x.bad@.len() > 0 ==> self.id().faulty) && exists|s: Sql<D>| #[trigger] self.once(s) && s.db().scrubbed(from, x),
    {
        if !self.gate.enter(true) {
            return None;
        }
        let h = self.lock.acquire_read();
        let core = h.borrow();
        let r = match &core.sql {
            Some(s) => if s.is_lent() {
                None
            } else {
                proof {
                    core.books.borrow().lemma_start(self.id(), s.log());
                    assert(self.once(*s));
                }
                s.check(from, n)
            },
            None => None,
        };
        h.release_read();
        self.gate.leave();
        r
    }

    /// `Sql::set_cache`.
    pub fn set_cache(&self, pages: usize) {
        if !self.gate.enter(false) {
            return;
        }
        let h = self.lock.acquire_read();
        if let Some(s) = &h.borrow().sql {
            s.set_cache(pages);
        }
        h.release_read();
        self.gate.leave();
    }

    /// Takes the database back, for one caller only: from here on every call of a clone or a handle is refused as `Closed`. Its log goes on from every `Told` there is, and what is `safe` in
    /// one is `acknowledged` in it (`sqllives::theorem_safe`). `None`: somebody has it already; or the device is out for a flush, if the `Gate` does not wait.
    pub fn close(&self) -> (r: Option<(Sql<D>, Tracked<Told>)>)
        ensures
            r matches Some((s, t)) ==> s.inv() && t@.id() == self.id() && t@.log() == s.log() && t@.tables() == s.tables() && t@.safe() == acknowledged(&s).len(),
    {
        self.close_after(&self.start)
    }

    /// `close`, for a client that holds `p`.
    pub fn close_after(&self, p: &Tracked<Told>) -> (r: Option<(Sql<D>, Tracked<Told>)>)
        ensures
            r matches Some((s, t)) ==> {
                &&& s.inv()
                &&& t@.id() == self.id()
                &&& t@.log() == s.log()
                &&& t@.tables() == s.tables()
                &&& t@.safe() == acknowledged(&s).len()
                &&& p@.id() == self.id() ==> t@.follows(p@) && p@.safe() <= t@.safe()
            },
    {
        if !self.gate.enter_alone(true) {
            return None;
        }
        let ghost id = self.id();
        let (mut core, h) = self.lock.acquire_write();
        let r = match core.sql.take() {
            None => None,
            Some(s) => if s.is_lent() {
                core.sql = Some(s);
                None
            } else {
                let tracked told;
                proof {
                    if p@.id() == id {
                        core.books.borrow().lemma_knows(p.borrow(), id, s.log());
                    }
                    told = vouch(core.books.borrow_mut(), id, s);
                }
                Some((s, Tracked(told)))
            },
        };
        h.release_write(core);
        self.gate.leave_alone();
        r
    }

    /// Takes the device out of the database, so that all that has committed can be flushed (`Flight::flush`) while the lock is free, and given back (`Flight::land`). Meanwhile sessions and
    /// readers begin and end, readers read what is in memory, and the rest is refused as `Busy`: another `depart` and `Session::run`. A flight that is dropped and not landed leaves the database so for ever.
    pub fn depart(&self) -> (r: Result<Departed<D, G>, Fail>)
        ensures
            r matches Ok(Departed::Done(t)) ==> t@.id() == self.id() && t@.all_safe(),
            r matches Ok(Departed::Out(f)) ==> f.id() == self.id(),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Busy) || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        self.depart_after(&self.start)
    }

    /// `depart`; and if `p` is of this database, all that is in `p` is among what is on the drive or goes there.
    pub fn depart_after(&self, p: &Tracked<Told>) -> (r: Result<Departed<D, G>, Fail>)
        ensures
            r matches Ok(Departed::Done(t)) ==> t@.id() == self.id() && t@.all_safe() && (p@.id() == self.id() ==> t@.follows(p@)),
            r matches Ok(Departed::Out(f)) ==> f.id() == self.id() && (p@.id() == self.id() ==> f.told().follows(p@)),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Busy) || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        if !self.gate.enter_alone(true) {
            return Err(Fail::Closed);
        }
        let (mut core, h) = self.lock.acquire_write();
        let r = self.out(&mut core, Tracked(p.borrow()));
        h.release_write(core);
        self.gate.leave_alone();
        r
    }

    /// `depart_after`, for who has the lock.
    fn out(&self, core: &mut Core<D>, Tracked(p): Tracked<&Told>) -> (r: Result<Departed<D, G>, Fail>)
        requires
            self.id().inv(*old(core)),
        ensures
            self.id().inv(*final(core)),
            r matches Ok(Departed::Done(t)) ==> t@.id() == self.id() && t@.all_safe() && (p.id() == self.id() ==> t@.follows(*p)),
            r matches Ok(Departed::Out(f)) ==> f.id() == self.id() && (p.id() == self.id() ==> f.told().follows(*p)),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Busy) || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        let ghost id = self.id();
        match core.sql.take() {
            None => Err(Fail::Closed),
            Some(mut s) => if s.is_dead() {
                core.sql = Some(s);
                Err(Fail::Closed)
            } else if s.is_lent() {
                core.sql = Some(s);
                Err(Fail::Store(DbError::Busy))
            } else {
                let ghost a = s;
                proof {
                    if p.id() == id {
                        core.books.borrow().lemma_knows(p, id, s.log());
                    }
                }
                let l = s.lend();
                proof {
                    lemma_still(id, a, s, core.books@);
                }
                match l {
                    Some(loan) => {
                        let tracked told;
                        let tracked tok;
                        proof {
                            told = vouch(core.books.borrow_mut(), id, s);
                            tok = core.air.borrow_mut().insert(0, loan);
                            assert(core.air@@ =~= aloft(s.lent()));
                        }
                        core.sql = Some(s);
                        self.gate.away();
                        Ok(Departed::Out(Flight { of: self.clone(), loan, from: Ghost(loan), tok: Tracked(tok), done: None, told: Tracked(told) }))
                    },
                    None => {
                        let ghost b = s;
                        let r = s.sync();
                        let tracked told;
                        proof {
                            lemma_still(id, b, s, core.books@);
                            told = vouch(core.books.borrow_mut(), id, s);
                            s.theorem();
                        }
                        core.sql = Some(s);
                        // a flight of its own
                        self.gate.away();
                        self.gate.back(r.is_ok());
                        match r {
                            Ok(()) => Ok(Departed::Done(Tracked(told))),
                            Err(e) => Err(e),
                        }
                    },
                }
            },
        }
    }

    /// Ends what the connections in the bin have open.
    fn tidy(&self, core: &mut Core<D>)
        requires
            self.id().inv(*old(core)),
        ensures
            self.id().inv(*final(core)),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost id = self.id();
        let (v, h) = self.bin.acquire_write();
        h.release_write(Vec::new());
        let mut v = v;
        while let Some(f) = v.pop()
            invariant
                id.inv(*core),
                forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).of(id.modes),
            decreases v@.len(),
        {
            restore(core, f, Ghost(id));
        }
    }

    /// `depart`, `flush` and `land`: all that had committed is on the drive.
    pub fn sync(&self) -> (r: Result<Tracked<Told>, Fail>)
        ensures
            r matches Ok(t) ==> t@.id() == self.id() && t@.all_safe(),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Busy) || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        self.sync_after(&self.start)
    }

    /// `sync`; and if `p` is of this database, all that is in `p` is on the drive.
    pub fn sync_after(&self, p: &Tracked<Told>) -> (r: Result<Tracked<Told>, Fail>)
        ensures
            r matches Ok(t) ==> t@.id() == self.id() && t@.all_safe() && (p@.id() == self.id() ==> t@.follows(p@)),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Busy) || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        match self.depart_after(p) {
            Ok(Departed::Done(t)) => Ok(t),
            Ok(Departed::Out(f)) => f.land(),
            Err(e) => Err(e),
        }
    }
}

/// A flush, or the way to it, that moved no connection and wrote no transaction.
proof fn lemma_still<D: Disk>(id: Id, a: Sql<D>, b: Sql<D>, bk: Pages)
    requires
        right(id, a, bk),
        !a.dead(),
        b.sound(),
        Sql::settled(&a, &b),
    ensures
        right(id, b, bk),
{
    a.theorem();
    assert(known(b, bk.modes@)) by {
        assert forall|i: int| #[trigger] bk.modes@.contains_key(i) implies 0 <= i < b.conns() && b.mode(i) == bk.modes@[i] by {}
    }
}

impl<D: Disk, G> Flight<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.tok@.id() == self.of.id().air
        &&& self.tok@.key() == 0
        &&& self.tok@.value() == self.from@
        &&& self.told@.id() == self.of.id()
        &&& match self.done {
            None => self.loan == self.from@ && self.loan.inv(),
            Some(r) => self.from@.flushed(&self.loan, r is Ok) && (r matches Err(e) ==> e is Io),
        }
    }

    pub closed spec fn id(&self) -> Id {
        self.of.id()
    }

    /// The log when it left: these transactions it puts on the drive.
    pub closed spec fn told(&self) -> Told {
        self.told@
    }

    /// Writes and flushes, without any lock.
    pub fn flush(self) -> (r: Self)
        ensures
            r.id() == self.id(),
            r.told() == self.told(),
    {
        proof {
            use_type_invariant(&self);
        }
        if self.done.is_some() {
            return self;
        }
        let mut loan = self.loan;
        let r = loan.flush();
        Flight { of: self.of, loan, from: self.from, tok: self.tok, done: Some(r), told: self.told }
    }
}

impl<D: Disk, G> Flight<D, G> {
    /// It came back to the database `a`, which has all that this flight knew, and left `b`, the same but for what a crash may take back. If the power failed meanwhile, even in the middle of
    /// the flush, it is as before or as after (`Sql::crash_safe`).
    pub open spec fn landed(&self, a: Sql<D>, b: Sql<D>) -> bool {
        &&& a.sound() && b.inv()
        &&& grows(self.told().log(), a.log())
        &&& self.told().safe() <= acknowledged(&a).len()
        &&& Sql::settled(&a, &b)
        &&& Sql::crash_safe(&a, &b)
    }
}

impl<D: Disk, G: Gate> Flight<D, G> {
    /// The device is back in its database. `Ok`: every transaction that had committed when it left, and any after that, is on the drive. After `Io` the database takes no more calls, and what was
    /// not `safe` may be there or not when it is opened again.
    pub fn land(self) -> (r: Result<Tracked<Told>, Fail>)
        ensures
            r matches Ok(t) ==> t@.id() == self.id() && t@.all_safe() && t@.follows(self.told()),
            r matches Err(Fail::Closed) || exists|a: Sql<D>, b: Sql<D>| #[trigger] self.landed(a, b),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        match self.land_with(false) {
            Ok((t, _)) => Ok(t),
            Err(e) => Err(e),
        }
    }

    /// `land`; and, if `look`, a snapshot of just what is on the drive now. Nobody can commit between the two, so it is never late.
    pub fn land_with(self, look: bool) -> (r: Result<(Tracked<Told>, Option<Reader<D, G>>), Fail>)
        ensures
            r matches Ok((t, x)) ==> t@.id() == self.id() && t@.all_safe() && t@.follows(self.told()) && (x matches Some(d) ==> {
                &&& d.id() == self.id()
                &&& d.tables() == d.told().tables()
                &&& d.told().all_safe()
                &&& d.told().follows(t@)
            }),
            r matches Err(Fail::Closed) || exists|a: Sql<D>, b: Sql<D>| #[trigger] self.landed(a, b),
            r matches Err(e) ==> e is Closed || e == Fail::Store(DbError::Io) && self.id().faulty,
    {
        let me = self.flush();
        proof {
            use_type_invariant(&me);
        }
        let Flight { of, loan, from, tok, done, told: before } = me;
        let done = match done {
            Some(r) => r,
            None => return Err(Fail::Closed),
        };
        let ok = done.is_ok();
        if !of.gate.enter_alone(false) {
            return Err(Fail::Closed);
        }
        let mut late_view: Option<Reader<D, G>> = None;
        let ghost id = of.id();
        let (mut core, h) = of.lock.acquire_write();
        of.tidy(&mut core);
        let r = match core.sql.take() {
            None => Err(Fail::Closed),
            Some(mut s) => {
                let ghost a = s;
                let ghost known_since: Told;
                proof {
                    tok.borrow().agree(core.air.borrow());
                    assert(aloft(a.lent())[0] == from@);
                    core.books.borrow().lemma_knows(before.borrow(), id, a.log());
                    let tracked t = vouch(core.books.borrow_mut(), id, a);
                    known_since = t;
                }
                s.land(loan, done, from);
                let tracked told;
                proof {
                    core.air.borrow_mut().delete_points_to(tok.get());
                    assert(core.air@@ =~= aloft(s.lent()));
                    lemma_still(id, a, s, core.books@);
                    told = vouch(core.books.borrow_mut(), id, s);
                    s.theorem();
                    before.borrow().theorem();
                    assert(known_since.follows(before@));
                    assert(self.landed(a, s));
                }
                let mut view = None;
                if look && ok {
                    assert(told.entries().is_prefix_of(core.books@.entries()));
                    match look_on(&mut s, &mut core.free, &mut core.books, Ghost(id)) {
                        Ok(x) => {
                            let d = Reader { of: of.clone(), snap: x.snap, tok: x.tok, told: x.told, late: x.late };
                            // it never is, right after a landing
                            if !d.is_late() {
                                view = Some(d);
                            } else {
                                late_view = Some(d);
                            }
                        },
                        Err(_) => {},
                    }
                }
                core.sql = Some(s);
                if ok {
                    Ok((Tracked(told), view))
                } else {
                    Err(Fail::Store(DbError::Io))
                }
            },
        };
        h.release_write(core);
        of.gate.back(ok);
        of.gate.leave_alone();
        if let Some(d) = late_view {
            d.end();
        }
        r
    }
}

/// `booked`, of all that a session knows.
proof fn learn<D: Disk>(tracked bk: &mut Pages, tracked k: &mut Knows, id: Id, a: Sql<D>, b: Sql<D>)
    requires
        right(id, a, *old(bk)),
        old(k).tok.id() == id.modes,
        b.sound(),
        acknowledged(&a).len() <= acknowledged(&b).len(),
        b.db().faulty() == a.db().faulty(),
        b.conns() == a.conns(),
        forall|i: int| 0 <= i < a.conns() && i != old(k).tok.key() ==> #[trigger] b.mode(i) == a.mode(i),
        grows(a.log(), b.log()),
        b.mode(old(k).tok.key()) matches Mode::Open { at, .. } ==> at <= b.log().done.len(),
    ensures
        right(id, b, *final(bk)),
        old(bk).entries().is_prefix_of(final(bk).entries()),
        final(k).tok.id() == id.modes,
        final(k).tok.key() == old(k).tok.key(),
        final(k).tok.value() == b.mode(old(k).tok.key()),
        final(k).tok.value() matches Mode::Open { at, .. } ==> at <= final(k).told.log().done.len(),
        final(k).told.id() == id,
        final(k).told.log() == b.log(),
        final(k).told.tables() == b.tables(),
        final(k).told.safe() == acknowledged(&b).len(),
        forall|p: Told| p.id() == id && #[trigger] p.entries().is_prefix_of(old(bk).entries()) ==> final(k).told.follows(p),
{
    k.told = booked(bk, &mut k.tok, id, a, b);
}

impl<D: Disk, G> Session<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.knows@.tok.id() == self.of.id().modes
        &&& self.knows@.tok.key() == self.c
        &&& self.knows@.told.id() == self.of.id()
        &&& self.knows@.tok.value() matches Mode::Open { at, .. } ==> at <= self.knows@.told.log().done.len() && (!self.late ==> at <= self.knows@.told.safe())
        &&& self.idle ==> self.knows@.tok.value() is Idle
    }

    pub closed spec fn id(&self) -> Id {
        self.of.id()
    }

    /// The connection, as `Sql` numbers it.
    pub closed spec fn conn(&self) -> int {
        self.c as int
    }

    /// Whether a transaction is open, and what it has said and sees. No other handle changes it.
    pub closed spec fn mode(&self) -> Mode {
        self.knows@.tok.value()
    }

    /// The log up to its last call.
    pub closed spec fn told(&self) -> Told {
        self.knows@.told
    }

    /// `true`: it has no transaction open, and none that failed and waits for ROLLBACK.
    pub fn is_idle(&self) -> (r: bool)
        ensures
            r ==> self.mode() is Idle,
    {
        proof {
            use_type_invariant(self);
        }
        self.idle
    }

    /// Every transaction that its last answer rests on is on the drive: all of them; or, in an open transaction, those that had committed when that began, which are the ones it sees.
    pub open spec fn grounded(&self) -> bool {
        match self.mode() {
            Mode::Open { at, .. } => at <= self.told().safe(),
            _ => self.told().all_safe(),
        }
    }

    /// The statement ran on the database `a`, which had all that this handle knew, and left `b`: its answer `r` is what `Sql::run` says.
    ///
    /// What was `safe` is `acknowledged` in `a`, and what is so in `b` is `safe` now: a crash, at any time from here on, keeps it (`sqllives::theorem_safe`).
    pub open spec fn ran(&self, to: &Self, a: Sql<D>, b: Sql<D>, sql: Seq<u8>, params: Seq<SVal>, r: Result<Out, Fail>, lazy: bool) -> bool {
        &&& a.inv() && b.inv()
        &&& !a.dead()
        &&& a.db().faulty() == self.id().faulty
        &&& grows(self.told().log(), a.log())
        &&& to.told().log() == b.log()
        &&& to.told().tables() == b.tables()
        &&& a.mode(self.conn()) == self.mode()
        &&& b.mode(self.conn()) == to.mode()
        &&& Sql::answered(&a, &b, self.conn(), sql, params, r)
        &&& Sql::one_more(&a, &b)
        &&& Sql::crash_safe(&a, &b)
        &&& Sql::later(&a, &b, lazy)
        &&& self.told().safe() <= acknowledged(&a).len()
        &&& acknowledged(&b).len() <= to.told().safe()
    }
}

/// What `Sql::run` and `run_lazy` say of a statement, in one word.
#[verifier::opaque]
spec fn did<D: Disk>(a: &Sql<D>, b: &Sql<D>, c: int, sql: Seq<u8>, params: Seq<SVal>, r: Result<Out, Fail>, lazy: bool) -> bool {
    &&& Sql::answered(a, b, c, sql, params, r)
    &&& Sql::one_more(a, b)
    &&& Sql::crash_safe(a, b)
    &&& Sql::later(a, b, lazy)
}

/// What connection `c` was told last rests on nothing that a crash can take back (`Session::grounded`).
spec fn stands<D: Disk>(s: &Sql<D>, c: int) -> bool {
    match s.mode(c) {
        Mode::Open { at, .. } => at <= acknowledged(s).len(),
        _ => acknowledged(s).len() == s.log().done.len(),
    }
}

/// One statement on connection `c`, and what others need to know of it. `late`: an open transaction may not stand. Then whether the connection may not, whether it is at rest, and the database as the statement left it, before it was asked what is late.
fn step<D: Disk>(s: &mut Sql<D>, c: usize, sql: &[u8], params: &Vec<Value>, lazy: bool, late: bool) -> (r: (Result<Out, Fail>, bool, bool, Ghost<Sql<D>>))
    requires
        old(s).inv(),
        !old(s).dead(),
        c < old(s).conns(),
        !late ==> (old(s).mode(c as int) matches Mode::Open { at, .. } ==> at <= acknowledged(old(s)).len()),
    ensures
        final(s).inv(),
        final(s).db().faulty() == old(s).db().faulty(),
        final(s).conns() == old(s).conns(),
        forall|i: int| 0 <= i < old(s).conns() && i != c ==> #[trigger] final(s).mode(i) == old(s).mode(i),
        grows(old(s).log(), final(s).log()),
        final(s).mode(c as int) matches Mode::Open { at, .. } ==> at <= final(s).log().done.len(),
        acknowledged(old(s)).len() <= acknowledged(final(s)).len(),
        !lazy && r.0 is Ok && final(s).log().done != old(s).log().done ==> acknowledged(final(s)).len() == final(s).log().done.len(),
        did(old(s), &r.3@, c as int, sql@, vals(params@), r.0, lazy),
        r.3@.inv(),
        r.3@.log() == final(s).log(),
        r.3@.tables() == final(s).tables(),
        r.3@.mode(c as int) == final(s).mode(c as int),
        acknowledged(&r.3@).len() <= acknowledged(final(s)).len(),
        !r.1 ==> stands(final(s), c as int),
        r.2 ==> final(s).mode(c as int) is Idle,
{
    let ghost a = *s;
    let was = s.open_txn(c);
    let r = if lazy {
        s.run_lazy(c, sql, params)
    } else {
        s.run(c, sql, params)
    };
    let ghost b = *s;
    // in the same transaction it sees what it saw when that began
    let now = s.is_late() && (late || was.is_none() || s.open_txn(c).is_none());
    proof {
        reveal(did);
        lemma_safe(&a, &b, lazy);
        b.theorem();
        s.theorem();
        assert(r is Ok ==> !b.dead() || b.log().done == a.log().done);
    }
    (r, now, s.at_rest(c), Ghost(b))
}

impl<D: Disk, G: Gate> Session<D, G> {
    /// `Sql::run` on this connection: what it commits is on the drive when it returns `Ok`, and all that committed before.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Fail>)
        ensures
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                ||| (r == Err::<Out, Fail>(Fail::Closed) || r == Err::<Out, Fail>(Fail::Store(DbError::Busy))) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r, false) && (r is Ok && b.log().done
                    != a.log().done ==> final(self).told().all_safe())
            }),
    {
        self.run_as(sql, params, false, false).0.0
    }

    /// `Sql::run_lazy` on this connection. `true`: the answer may rest on something that is not on the drive yet, its own commit or that of another session, also one from before the open
    /// transaction began, so nobody else should be told before a flight that departs after this has landed.
    pub fn run_lazy(&mut self, sql: &[u8], params: &Vec<Value>) -> (r: (Result<Out, Fail>, bool))
        ensures
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                ||| (r.0 == Err::<Out, Fail>(Fail::Closed) || r.0 == Err::<Out, Fail>(Fail::Store(DbError::Busy))) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r.0, true) && (!r.1 ==> final(self).grounded())
            }),
    {
        self.run_as(sql, params, true, false).0
    }

    /// `run_lazy`; and if that left something to flush and the gate says so (`Gate::lead`), `depart_after` this, in the same step. An error of that is not told: the next `depart` meets it again.
    pub fn run_off(&mut self, sql: &[u8], params: &Vec<Value>) -> (r: ((Result<Out, Fail>, bool), Option<Departed<D, G>>))
        ensures
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                let r = r.0;
                ||| (r.0 == Err::<Out, Fail>(Fail::Closed) || r.0 == Err::<Out, Fail>(Fail::Store(DbError::Busy))) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r.0, true) && (!r.1 ==> final(self).grounded())
            }),
            r.1 matches Some(Departed::Done(t)) ==> t@.id() == final(self).id() && t@.all_safe() && t@.follows(final(self).told()),
            r.1 matches Some(Departed::Out(f)) ==> f.id() == final(self).id() && f.told().follows(final(self).told()),
    {
        self.run_as(sql, params, true, true)
    }

    fn run_in(&mut self, core: &mut Core<D>, sql: &[u8], params: &Vec<Value>, lazy: bool) -> (r: (Result<Out, Fail>, bool))
        requires
            old(self).id().inv(*old(core)),
        ensures
            final(self).id().inv(*final(core)),
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                ||| (r.0 == Err::<Out, Fail>(Fail::Closed) || r.0 == Err::<Out, Fail>(Fail::Store(DbError::Busy))) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r.0, lazy) && (!r.1 ==> final(self).grounded()) && (!lazy && r.0 is Ok && b.log().done
                    != a.log().done ==> final(self).told().all_safe())
            }),
    {
        proof {
            use_type_invariant(&*self);
            self.knows.borrow().told.theorem();
        }
        let ghost id = self.of.id();
        let ghost me = *self;
        match core.sql.take() {
            None => (Err(Fail::Closed), false),
            Some(mut s) => if s.is_dead() {
                core.sql = Some(s);
                (Err(Fail::Closed), false)
            } else if s.is_lent() {
                core.sql = Some(s);
                (Err(Fail::Store(DbError::Busy)), false)
            } else {
                let ghost a = s;
                proof {
                    self.knows.borrow().tok.agree(&core.books.borrow().modes);
                    core.books.borrow().lemma_knows(&self.knows.borrow().told, id, s.log());
                    let tracked t = vouch(core.books.borrow_mut(), id, s);
                    assert(t.follows(self.knows@.told));
                }
                let (r, late, idle, b) = step(&mut s, self.c, sql, params, lazy, self.late);
                // until both are renewed
                self.late = true;
                self.idle = false;
                proof {
                    learn(core.books.borrow_mut(), self.knows.borrow_mut(), id, a, s);
                }
                self.late = late;
                self.idle = idle;
                proof {
                    reveal(did);
                    assert(me.ran(self, a, b@, sql@, vals(params@), r, lazy));
                    assert(!late ==> self.grounded());
                }
                core.sql = Some(s);
                (r, late)
            },
        }
    }

    fn run_as(&mut self, sql: &[u8], params: &Vec<Value>, lazy: bool, off: bool) -> (r: ((Result<Out, Fail>, bool), Option<Departed<D, G>>))
        ensures
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                let r = r.0;
                ||| (r.0 == Err::<Out, Fail>(Fail::Closed) || r.0 == Err::<Out, Fail>(Fail::Store(DbError::Busy))) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r.0, lazy) && (!r.1 ==> final(self).grounded()) && (!lazy && r.0 is Ok && b.log().done
                    != a.log().done ==> final(self).told().all_safe())
            }),
            !off ==> r.1 is None,
            r.1 matches Some(Departed::Done(t)) ==> t@.id() == final(self).id() && t@.all_safe() && t@.follows(final(self).told()),
            r.1 matches Some(Departed::Out(f)) ==> f.id() == final(self).id() && f.told().follows(final(self).told()),
    {
        proof {
            use_type_invariant(&*self);
        }
        // what the lock gives is borrowed from this one
        let of = self.of.clone();
        if !of.gate.enter_alone(true) {
            return ((Err(Fail::Closed), false), None);
        }
        let (mut core, h) = of.lock.acquire_write();
        of.tidy(&mut core);
        let r = self.run_in(&mut core, sql, params, lazy);
        let mut gone = None;
        if r.1 && off && of.gate.lead() {
            if let Ok(d) = of.out(&mut core, Tracked(&self.knows.borrow().told)) {
                gone = Some(d);
            }
        }
        h.release_write(core);
        of.gate.leave_alone();
        (r, gone)
    }

    /// Rolls back what is open and gives the connection back.
    pub fn end(self) {
        proof {
            use_type_invariant(&self);
        }
        let Session { of, c, knows, late, idle } = self;
        let tracked tok;
        proof {
            tok = knows.get().tok;
        }
        of.leave(Free { c, tok: Tracked(tok) });
    }
}

impl<D: Disk, G: Gate> Many<D, G> {
    fn leave(&self, f: Free)
        requires
            f.tok@.id() == self.id().modes,
            f.tok@.key() == f.c,
    {
        if !self.gate.enter_alone(false) {
            return;
        }
        let (mut core, h) = self.lock.acquire_write();
        restore(&mut core, f, Ghost(self.id()));
        h.release_write(core);
        self.gate.leave_alone();
    }
}

/// Rolls back what the connection has open, and it is free.
fn restore<D: Disk>(core: &mut Core<D>, f: Free, Ghost(id): Ghost<Id>)
    requires
        id.inv(*old(core)),
        f.of(id.modes),
    ensures
        id.inv(*final(core)),
{
    let mut f = f;
    if let Some(mut s) = core.sql.take() {
        let ghost a = s;
        proof {
            f.tok.borrow().agree(&core.books.borrow().modes);
        }
        s.leave(f.c);
        proof {
            let tracked _t = booked(core.books.borrow_mut(), f.tok.borrow_mut(), id, a, s);
        }
        core.sql = Some(s);
        core.free.push(f);
    }
}

impl<D: Disk, G> Reader<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.tok@.id() == self.of.id().modes
        &&& self.tok@.key() == self.snap.conn()
        &&& self.tok@.value() matches Mode::Open { sees, .. } && sees == self.snap.tables()
        &&& self.told@.id() == self.of.id()
        &&& !self.late ==> self.told@.all_safe()
    }

    pub closed spec fn id(&self) -> Id {
        self.of.id()
    }

    /// Whether something it sees may not be on the drive yet: nobody else should be told of it before a flight that departs after this, or is out, has landed.
    pub fn is_late(&self) -> (r: bool)
        ensures
            !r ==> self.told().all_safe(),
    {
        proof {
            use_type_invariant(self);
        }
        self.late
    }

    /// What it sees.
    pub closed spec fn tables(&self) -> SDb {
        self.snap.tables()
    }

    /// The log when it began, which led to `tables` (`Told::theorem`).
    pub closed spec fn told(&self) -> Told {
        self.told@
    }

    pub closed spec fn snap(&self) -> KvMap {
        self.snap.snap()
    }
}

/// Why an access of `Sight` failed.
enum Why {
    Write,
    Closed,
    /// The device is out.
    Busy,
    Store(DbError),
}

/// A reader's snapshot as the map a statement runs on.
struct Sight<'a, D: Disk, G> {
    of: &'a Reader<D, G>,
    why: Option<Why>,
}

spec fn fair(why: Why, faulty: bool) -> bool {
    why matches Why::Store(e) ==> (e is Read || e is Corrupt) && faulty
}

fn why_not(e: DbError, lent: bool) -> (r: Why)
    ensures
        lent ==> r is Busy,
        !lent ==> (r matches Why::Store(e) && (e is Read || e is Corrupt)),
{
    if lent {
        return Why::Busy;
    }
    Why::Store(
        match e {
            DbError::Corrupt(p) => DbError::Corrupt(p),
            DbError::Read(p) => DbError::Read(p),
            _ => DbError::Read(Place::Unsaid),
        },
    )
}

/// The database and the open transaction of a reader.
fn look_in<'a, D: Disk>(core: &'a Core<D>, snap: &SqlSnap, tok: &Tracked<GhostPointsTo<int, Mode>>, Ghost(id): Ghost<Id>) -> (r: Option<(&'a Db<D>, u64)>)
    requires
        id.inv(*core),
        tok@.id() == id.modes,
        tok@.key() == snap.conn(),
        tok@.value() matches Mode::Open { sees, .. } && sees == snap.tables(),
    ensures
        r matches Some((d, t)) ==> {
            &&& d.inv() && !d.dead()
            &&& d.active(t as nat)
            &&& d.seen(t as nat) == snap.snap()
            &&& d.faulty() == id.faulty
        },
{
    let s = match &core.sql {
        Some(s) => s,
        None => return None,
    };
    if s.db.is_dead() {
        return None;
    }
    proof {
        tok.borrow().agree(&core.books.borrow().modes);
        snap.lemma_rel();
        s.lemma_sees(snap.conn(), snap.snap());
    }
    match s.conns[snap.number()].state {
        State::Open(t) => Some((&s.db, t)),
        _ => None,
    }
}

impl<'a, D: Disk, G: Gate> OrderedMap for Sight<'a, D, G> {
    type Error = ();

    type Base = Reader<D, G>;

    #[verifier::prophetic]
    closed spec fn base(&self) -> Reader<D, G> {
        *self.of
    }

    closed spec fn view(&self) -> Map<Bytes, Bytes> {
        self.of.snap()
    }

    closed spec fn inv(&self) -> bool {
        self.why matches Some(w) ==> fair(w, self.of.id().faulty)
    }

    closed spec fn failed(&self) -> bool {
        self.why is Some
    }

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, ()>) {
        let x = self.of;
        let r = match x.get_at(key, false) {
            Err(Why::Busy) => x.get_at(key, true),
            r => r,
        };
        match r {
            Ok(o) => Ok(o),
            Err(w) => {
                self.why = Some(w);
                Err(())
            },
        }
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, ()>) {
        let x = self.of;
        let r = match x.seek_at(from, false) {
            Err(Why::Busy) => x.seek_at(from, true),
            r => r,
        };
        proof {
            crate::sql::lemma_orders();
        }
        match r {
            Ok(o) => Ok(o),
            Err(w) => {
                self.why = Some(w);
                Err(())
            },
        }
    }

    fn chunk(&mut self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Rows, ()>) {
        match self.of.rows(from, to, most) {
            Ok(c) => {
                proof {
                    lemma_chunk(c, self.view(), from@, key_view(to));
                }
                Ok(Rows { rows: c.rows, next: c.next })
            },
            Err(w) => {
                self.why = Some(w);
                Err(())
            },
        }
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), ()>) {
        self.why = Some(Why::Write);
        Err(())
    }

    fn delete(&mut self, key: &[u8]) -> (r: Result<(), ()>) {
        self.why = Some(Why::Write);
        Err(())
    }
}

impl<D: Disk, G: Gate> Reader<D, G> {
    /// Runs the text of one statement that only reads.
    pub fn query(&self, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Refused>)
        ensures
            match r {
                Ok(o) => means(sql@, vals(params@), self.tables()) == Ok::<(SDb, SOut), SqlErr>((self.tables(), o@)),
                Err(Refused::Sql(e)) => means(sql@, vals(params@), self.tables()) == Err::<(SDb, SOut), SqlErr>(e),
                Err(Refused::Store(e)) => (e is Read || e is Corrupt) && self.id().faulty,
                Err(_) => true,
            },
    {
        let ghost d = self.tables();
        let ghost v = vals(params@);
        proof {
            use_type_invariant(self);
            self.snap.lemma_rel();
            lemma_is_rel(self.snap());
            lemma_means(sql@, v, d);
        }
        let (k, q) = read(sql);
        proof {
            lemma_text(sql@, q, v, d);
        }
        let q = match (k, q) {
            (_, None) => return Err(Refused::Sql(SqlErr::Syntax)),
            (Kind::Other, Some(q)) => q,
            _ => return Err(Refused::ReadOnly),
        };
        let mut m = Sight { of: self, why: None };
        let r = asked(&mut m, &q, params, Ghost(d));
        proof {
            if r is Ok {
                lemma_rel_next(self.snap(), self.snap(), q@, v);
            }
        }
        match r {
            Ok(o) => Ok(o),
            Err(DbErr::Sql(e)) => Err(Refused::Sql(e)),
            Err(DbErr::Store(_)) => match m.why {
                Some(Why::Store(e)) => Err(Refused::Store(e)),
                Some(Why::Write) => Err(Refused::ReadOnly),
                Some(Why::Busy) => Err(Refused::Busy),
                _ => Err(Refused::Closed),
            },
        }
    }

    /// A copy to be, on the new device `dev`, of this snapshot.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> (r: Result<Copying<'_, D, G, E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.id() == self.id() && c.tables() == self.tables() && !c.closed(),
    {
        let to = self.snap.copier(dev, log)?;
        Ok(Copying { of: self, to, got: None })
    }

    // One access each; if not `home`, `Busy` when it needs a page that is not in memory and the device is out.

    fn get_at(&self, key: &[u8], home: bool) -> (r: Result<Option<Vec<u8>>, Why>)
        ensures
            r matches Ok(o) ==> val_view(o) == lookup(self.snap(), key@),
            r matches Err(w) ==> !(w is Write) && fair(w, self.id().faulty),
    {
        proof {
            use_type_invariant(self);
        }
        if !self.of.gate.enter(home) {
            return Err(Why::Closed);
        }
        let h = self.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &self.snap, &self.tok, Ghost(self.of.id())) {
            Some((d, t)) => match d.look(t, key) {
                Ok(o) => Ok(o.0),
                Err(e) => Err(why_not(e, d.is_lent())),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        self.of.gate.leave();
        r
    }

    fn seek_at(&self, from: &[u8], home: bool) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Why>)
        ensures
            r matches Ok(o) ==> is_seek(pair_view(o), self.snap(), from@),
            r matches Err(w) ==> !(w is Write) && fair(w, self.id().faulty),
    {
        proof {
            use_type_invariant(self);
        }
        if !self.of.gate.enter(home) {
            return Err(Why::Closed);
        }
        let h = self.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &self.snap, &self.tok, Ghost(self.of.id())) {
            Some((d, t)) => match d.look_seek(t, from) {
                Ok(o) => Ok(o),
                Err(e) => Err(why_not(e, d.is_lent())),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        self.of.gate.leave();
        r
    }

    fn rows_at(&self, from: &[u8], to: Option<&[u8]>, most: usize, home: bool) -> (r: Result<Chunk, Why>)
        requires
            most > 0,
        ensures
            r matches Ok(c) ==> {
                &&& is_scan(pairs_view(c.rows@), self.snap(), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next is Some ==> c.rows@.len() > 0
                &&& c.rows@.len() <= most
            },
            r matches Err(w) ==> !(w is Write) && fair(w, self.id().faulty),
    {
        proof {
            use_type_invariant(self);
        }
        if !self.of.gate.enter(home) {
            return Err(Why::Closed);
        }
        let h = self.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &self.snap, &self.tok, Ghost(self.of.id())) {
            Some((d, t)) => match d.look_chunk(t, from, to, most) {
                Ok(o) => Ok(o),
                Err(e) => Err(why_not(e, d.is_lent())),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        self.of.gate.leave();
        r
    }

    /// The entries of the snapshot in this range, some of them.
    fn rows(&self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Chunk, Why>)
        requires
            most > 0,
        ensures
            r matches Ok(c) ==> {
                &&& is_scan(pairs_view(c.rows@), self.snap(), from@, ends(c.next, opt_view(to)))
                &&& goes_on(c.next, from@, opt_view(to))
                &&& c.next is Some ==> c.rows@.len() > 0
                &&& c.rows@.len() <= most
            },
            r matches Err(w) ==> !(w is Write) && fair(w, self.id().faulty),
    {
        match self.rows_at(from, to, most, false) {
            Err(Why::Busy) => self.rows_at(from, to, most, true),
            r => r,
        }
    }

    /// Gives the snapshot back.
    pub fn end(self) {
        proof {
            use_type_invariant(&self);
        }
        let Reader { of, snap, tok, told, late } = self;
        of.leave(Free { c: snap.number(), tok });
    }

    /// `end`, but it waits for nobody: the database lets go of what the snapshot sees at the next `run` or `land`.
    pub fn shed(self) {
        proof {
            use_type_invariant(&self);
            use_type_invariant(&self.of);
        }
        let Reader { of, snap, tok, told, late } = self;
        let (mut v, h) = of.bin.acquire_write();
        v.push(Free { c: snap.number(), tok });
        h.release_write(v);
    }
}

/// A copy of the snapshot of one reader, and of no other. Reading and writing are apart: whatever becomes of the copy's device, the source has no part in it.
pub struct Copying<'a, D: Disk, G, E: Disk> {
    of: &'a Reader<D, G>,
    to: Copier<E>,
    /// Read and not written.
    got: Option<Chunk>,
}

impl<'a, D: Disk, G, E: Disk> Copying<'a, D, G, E> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.to.on_track()
        &&& self.to.snap() == self.of.snap()
        &&& self.got matches Some(c) ==> gives(c, self.of.snap(), self.to.next())
    }

    /// The source.
    pub closed spec fn id(&self) -> Id {
        self.of.id()
    }

    /// What it will have.
    pub closed spec fn tables(&self) -> SDb {
        self.of.tables()
    }

    /// Its device failed.
    pub closed spec fn closed(&self) -> bool {
        self.to.closed()
    }
}

impl<'a, D: Disk, G: Gate, E: Disk> Copying<'a, D, G, E> {
    /// Reads at most `most` entries more, if those before are written.
    pub fn fetch(&mut self, most: usize) -> (r: Result<(), Stop>)
        ensures
            final(self).id() == old(self).id(),
            final(self).tables() == old(self).tables(),
            final(self).closed() == old(self).closed(),
            r matches Err(e) ==> (e matches Stop::Source(e) && (e is Closed || e is Busy || (e is Read || e is Corrupt) && final(self).id().faulty)),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.got.is_some() {
            return Ok(());
        }
        let from = match self.to.place() {
            Some(from) => from,
            None => return Ok(()),
        };
        match self.of.rows(from, None, if most == 0 { 1 } else { most }) {
            Ok(c) => {
                self.got = Some(c);
                Ok(())
            },
            Err(Why::Store(e)) => Err(Stop::Source(read_error(e))),
            Err(Why::Busy) => Err(Stop::Source(Error::Busy)),
            Err(_) => Err(Stop::Source(Error::Closed)),
        }
    }

    /// Writes what `fetch` read; `true` when all is there.
    pub fn store(self) -> (r: (Self, Result<bool, Stop>))
        ensures
            r.0.id() == self.id(),
            r.0.tables() == self.tables(),
            r.1 matches Ok(_) ==> !r.0.closed(),
            r.1 matches Err(e) ==> e is Dest,
    {
        proof {
            use_type_invariant(&self);
        }
        let Copying { of, to, got } = self;
        let mut to = to;
        if to.is_closed() {
            return (Copying { of, to, got }, Err(Stop::Dest(Error::Closed)));
        }
        let r = match got {
            None => Ok(to.is_done()),
            Some(c) => go_on(&mut to, c, Ghost(of.snap())),
        };
        (Copying { of, to, got: None }, r)
    }

    /// The copy as a SQL database, once it is whole: these tables, durable.
    pub fn finish(self) -> (r: Result<Sql<E>, Self>)
        ensures
            r matches Ok(d) ==> d.inv() && !d.dead() && d.tables() == self.tables(),
            r matches Err(c) ==> c == self,
    {
        proof {
            use_type_invariant(&self);
        }
        let Copying { of, to, got } = self;
        match of.snap.finish(to) {
            Ok(d) => Ok(d),
            Err(to) => Err(Copying { of, to, got }),
        }
    }
}

/// `execute_stmt`, away from what `Reader` is.
fn asked<M: OrderedMap>(m: &mut M, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        db_query::exec::ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
{
    db_query::exec::execute_stmt(m, q, params, Ghost(db)).0
}

} // verus!
