//! A SQL database for many threads. `Many` can be copied and sent. A `Session` is a connection that one thread at a time uses; its calls run one after the other with
//! those of all other sessions, as `Sql::run` says. A `Reader` is a snapshot: any number of threads ask it any number of statements that only read, beside each other and
//! beside the sessions: the lock is taken for each access to the store, not for the statement, so a long SELECT holds nobody up. What a reader sees is all that had
//! committed when it began, whatever commits later.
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
use core::cmp::Ordering;
#[allow(unused_imports)]
#[cfg(verus_only)]
use db_query::map::{is_least_from, is_run, key_view};
use db_query::map::{OrderedMap, Rows};
#[cfg(verus_only)]
use db_query::store::ready;
#[cfg(verus_only)]
use db_txn::batch::val_view;
use std::sync::Arc;
#[allow(unused_imports)]
use vstd::resource::map::*;
use vstd::rwlock::*;

verus! {

/// Where threads wait for the lock: `enter` and `leave` around a read, any number at once, `enter_alone` and `leave_alone` around everything else. `false`: nobody may go there any more.
pub trait Gate {
    fn enter(&self) -> bool;

    fn leave(&self);

    fn enter_alone(&self) -> bool;

    fn leave_alone(&self);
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
}

/// Each handle is right about its connection.
spec fn known<D: Disk>(s: Sql<D>, m: Map<int, Mode>) -> bool {
    forall|c: int| #[trigger] m.contains_key(c) ==> 0 <= c < s.conns() && s.mode(c) == m[c]
}

spec fn right<D: Disk>(id: Id, s: Sql<D>, b: Pages) -> bool {
    &&& s.inv()
    &&& s.db().faulty() == id.faulty
    &&& b.say(id, s.log())
    &&& known(s, b.modes@)
}

spec fn unused(id: Id, f: Free) -> bool {
    f.tok@.id() == id.modes && f.tok@.key() == f.c && f.tok@.value() is Idle
}

impl<D: Disk> RwLockPredicate<Core<D>> for Id {
    closed spec fn inv(self, c: Core<D>) -> bool {
        &&& c.sql matches Some(s) ==> right(self, s, c.books@)
        &&& forall|i: int| 0 <= i < c.free@.len() ==> unused(self, #[trigger] c.free@[i])
    }
}

/// Why a reader has no answer.
pub enum Refused {
    /// The statement's own error.
    Sql(SqlErr),
    /// The device failed.
    Store(DbError),
    /// It is no statement that only reads.
    ReadOnly,
    /// The database was closed, or its device failed in a commit.
    Closed,
}

/// One SQL database for any number of threads.
pub struct Many<D: Disk, G> {
    lock: Arc<RwLock<Core<D>, Id>>,
    gate: Arc<G>,
    /// The log when it was shared.
    start: Tracked<Told>,
}

/// A connection.
pub struct Session<D: Disk, G> {
    of: Many<D, G>,
    c: usize,
    tok: Tracked<GhostPointsTo<int, Mode>>,
    told: Tracked<Told>,
}

/// A snapshot.
pub struct Reader<D: Disk, G> {
    of: Many<D, G>,
    snap: SqlSnap,
    tok: Tracked<GhostPointsTo<int, Mode>>,
    told: Tracked<Told>,
}

impl<D: Disk> Sql<D> {
    /// Ends what connection `c` has open, and its limit is a new one's.
    fn leave(&mut self, c: usize)
        requires
            old(self).inv(),
            c < old(self).conns(),
        ensures
            final(self).inv(),
            final(self).conns() == old(self).conns(),
            forall|i: int| 0 <= i < old(self).conns() && i != c ==> #[trigger] final(self).mode(i) == old(self).mode(i),
            final(self).mode(c as int) is Idle,
            final(self).tables() == old(self).tables(),
            final(self).db().faulty() == old(self).db().faulty(),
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
            self.inv(),
            0 <= c < self.conns(),
            self.mode(c) matches Mode::Open { sees, .. } && sees == rel(m),
            is_rel(m),
        ensures
            self.conns@[c].state matches State::Open(t) && self.db.active(t as nat) && self.db.seen(t as nat) == m,
            self.db.inv(),
            self.db.lent() is None,
    {
        assert(conn_ok(&self.db, self.log@, self.conns@[c]));
        if let State::Open(t) = self.conns@[c].state {
            lemma_same_map(self.db.seen(t as nat), m);
        }
    }
}

/// Everything a handle needs back after a call that took connection `c` from the mode in its token to the one in `b`.
proof fn booked<D: Disk>(tracked bk: &mut Pages, tracked tok: &mut GhostPointsTo<int, Mode>, id: Id, a: Sql<D>, b: Sql<D>) -> (tracked r: Told)
    requires
        right(id, a, *old(bk)),
        old(tok).id() == id.modes,
        b.inv(),
        b.db().faulty() == a.db().faulty(),
        b.conns() == a.conns(),
        forall|i: int| 0 <= i < a.conns() && i != old(tok).key() ==> #[trigger] b.mode(i) == a.mode(i),
        grows(a.log(), b.log()),
    ensures
        right(id, b, *final(bk)),
        final(tok).id() == id.modes,
        final(tok).key() == old(tok).key(),
        final(tok).value() == b.mode(old(tok).key()),
        r.id() == id,
        r.log() == b.log(),
        r.tables() == b.tables(),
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
    let tracked r = bk.told(id, b.log(), b.tables());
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

impl<D: Disk, G> Clone for Many<D, G> {
    fn clone(&self) -> (r: Self)
        ensures
            r.id() == self.id(),
    {
        proof {
            use_type_invariant(self);
        }
        Many { lock: self.lock.clone(), gate: self.gate.clone(), start: Tracked(self.start.borrow().duplicate()) }
    }
}

impl<D: Disk, G> Many<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.start@.id() == self.lock.pred()
    }

    /// Which database it is.
    pub closed spec fn id(&self) -> Id {
        self.lock.pred()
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
        let tracked b;
        let tracked start;
        let ghost id: Id;
        proof {
            sql.theorem();
            let tracked (x, y) = Pages::new(sql.log(), sql.db().faulty());
            b = x;
            id = y@;
            start = b.told(id, sql.log(), sql.tables());
        }
        let lock = RwLock::new(Core { sql: Some(sql), free: Vec::new(), books: Tracked(b) }, Ghost(id));
        Many { lock: Arc::new(lock), gate: Arc::new(gate), start: Tracked(start) }
    }

    /// A new connection.
    pub fn session(&self) -> (r: Result<Session<D, G>, Fail>)
        ensures
            r matches Ok(x) ==> x.id() == self.id() && x.mode() is Idle,
            r matches Err(e) ==> e is Closed,
    {
        if !self.gate.enter_alone() {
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
                    s.theorem();
                    told = core.books.borrow().told(id, s.log(), s.tables());
                }
                core.sql = Some(s);
                Ok(Session { of: self.clone(), c: f.c, tok: f.tok, told: Tracked(told) })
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
        if !self.gate.enter_alone() {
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
                let ghost e0 = core.books@.entries();
                let mut f = seat(&mut s, &mut core.free, &mut core.books, Ghost(id));
                let ghost a = s;
                proof {
                    f.tok.borrow().agree(&core.books.borrow().modes);
                }
                let r = SqlSnap::begin(&mut s, f.c);
                let tracked told;
                proof {
                    told = booked(core.books.borrow_mut(), f.tok.borrow_mut(), id, a, s);
                }
                core.sql = Some(s);
                match r {
                    Ok(snap) => Ok(Reader { of: self.clone(), snap, tok: f.tok, told: Tracked(told) }),
                    Err(e) => {
                        core.free.push(f);
                        Err(e)
                    },
                }
            },
        };
        h.release_write(core);
        self.gate.leave_alone();
        r
    }

    /// One step of a scrub (`Sql::check`), beside whoever reads.
    pub fn check(&self, from: u64, n: u64) -> (r: Option<Scrub>)
        ensures
            r matches Some(s) ==> (s.bad@.len() > 0 ==> self.id().faulty),
    {
        if !self.gate.enter() {
            return None;
        }
        let h = self.lock.acquire_read();
        let r = match &h.borrow().sql {
            Some(s) => s.check(from, n),
            None => None,
        };
        h.release_read();
        self.gate.leave();
        r
    }

    /// `Sql::set_cache`.
    pub fn set_cache(&self, pages: usize) {
        if !self.gate.enter() {
            return;
        }
        let h = self.lock.acquire_read();
        if let Some(s) = &h.borrow().sql {
            s.set_cache(pages);
        }
        h.release_read();
        self.gate.leave();
    }

    /// Takes the database back, for one caller only: from here on every call of a clone or a handle is refused as `Closed`. Its log goes on from every `Told` there is.
    pub fn close(&self) -> (r: Option<(Sql<D>, Tracked<Told>)>)
        ensures
            r matches Some((s, t)) ==> s.inv() && t@.id() == self.id() && t@.log() == s.log() && t@.tables() == s.tables(),
    {
        if !self.gate.enter_alone() {
            return None;
        }
        let (mut core, h) = self.lock.acquire_write();
        let r = match core.sql.take() {
            None => None,
            Some(s) => {
                let tracked told;
                proof {
                    s.theorem();
                    told = core.books.borrow().told(self.id(), s.log(), s.tables());
                }
                Some((s, Tracked(told)))
            },
        };
        h.release_write(core);
        self.gate.leave_alone();
        r
    }
}

impl<D: Disk, G> Session<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.tok@.id() == self.of.id().modes
        &&& self.tok@.key() == self.c
        &&& self.told@.id() == self.of.id()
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
        self.tok@.value()
    }

    /// The log up to its last call.
    pub closed spec fn told(&self) -> Told {
        self.told@
    }

    /// The statement ran on the database `a`, which had all that this handle knew, and left `b`: its answer `r` is what `Sql::run` says.
    pub open spec fn ran(&self, to: &Self, a: Sql<D>, b: Sql<D>, sql: Seq<u8>, params: Seq<SVal>, r: Result<Out, Fail>) -> bool {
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
    }
}

impl<D: Disk, G: Gate> Session<D, G> {
    /// `Sql::run` on this connection.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Fail>)
        ensures
            final(self).id() == old(self).id(),
            final(self).conn() == old(self).conn(),
            final(self).told().follows(old(self).told()),
            ({
                ||| r == Err::<Out, Fail>(Fail::Closed) && final(self).mode() == old(self).mode()
                ||| exists|a: Sql<D>, b: Sql<D>| #[trigger] old(self).ran(final(self), a, b, sql@, vals(params@), r)
            }),
    {
        proof {
            use_type_invariant(&*self);
            self.told.borrow().theorem();
        }
        if !self.of.gate.enter_alone() {
            return Err(Fail::Closed);
        }
        let ghost id = self.of.id();
        let ghost me = *self;
        let (mut core, h) = self.of.lock.acquire_write();
        let r = match core.sql.take() {
            None => Err(Fail::Closed),
            Some(mut s) => {
                let ghost a = s;
                proof {
                    self.tok.borrow().agree(&core.books.borrow().modes);
                    core.books.borrow().lemma_knows(self.told.borrow(), id, s.log());
                    let tracked t = core.books.borrow().told(id, s.log(), s.tables());
                    assert(t.follows(self.told@));
                }
                let r = s.run(self.c, sql, params);
                let tracked told;
                proof {
                    told = booked(core.books.borrow_mut(), self.tok.borrow_mut(), id, a, s);
                }
                self.told = Tracked(told);
                proof {
                    if !a.dead() {
                        assert(me.ran(self, a, s, sql@, vals(params@), r));
                    }
                }
                core.sql = Some(s);
                r
            },
        };
        h.release_write(core);
        self.of.gate.leave_alone();
        r
    }

    /// Rolls back what is open and gives the connection back.
    pub fn end(self) {
        proof {
            use_type_invariant(&self);
        }
        let Session { of, c, tok, told } = self;
        of.leave(Free { c, tok });
    }
}

impl<D: Disk, G: Gate> Many<D, G> {
    fn leave(&self, f: Free)
        requires
            f.tok@.id() == self.id().modes,
            f.tok@.key() == f.c,
    {
        if !self.gate.enter_alone() {
            return;
        }
        let ghost id = self.id();
        let mut f = f;
        let (mut core, h) = self.lock.acquire_write();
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
        h.release_write(core);
        self.gate.leave_alone();
    }
}

impl<D: Disk, G> Reader<D, G> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.tok@.id() == self.of.id().modes
        &&& self.tok@.key() == self.snap.conn()
        &&& self.tok@.value() matches Mode::Open { sees, .. } && sees == self.snap.tables()
        &&& self.told@.id() == self.of.id()
    }

    pub closed spec fn id(&self) -> Id {
        self.of.id()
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

fn why_not(e: DbError) -> (r: Why)
    ensures
        r matches Why::Store(e) && (e is Read || e is Corrupt),
{
    Why::Store(
        match e {
            DbError::Corrupt => DbError::Corrupt,
            _ => DbError::Read,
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
            &&& d.inv() && !d.dead() && d.lent() is None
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
        proof {
            use_type_invariant(x);
        }
        if !x.of.gate.enter() {
            self.why = Some(Why::Closed);
            return Err(());
        }
        let h = x.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &x.snap, &x.tok, Ghost(x.of.id())) {
            Some((d, t)) => match d.look(t, key) {
                Ok(o) => Ok(o.0),
                Err(e) => Err(why_not(e)),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        x.of.gate.leave();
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
        proof {
            use_type_invariant(x);
        }
        if !x.of.gate.enter() {
            self.why = Some(Why::Closed);
            return Err(());
        }
        let h = x.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &x.snap, &x.tok, Ghost(x.of.id())) {
            Some((d, t)) => match d.look_seek(t, from) {
                Ok(o) => Ok(o),
                Err(e) => Err(why_not(e)),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        x.of.gate.leave();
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
                lemma_rel(self.snap(), sem(q@, v, d)->Ok_0.0);
            }
        }
        match r {
            Ok(o) => Ok(o),
            Err(DbErr::Sql(e)) => Err(Refused::Sql(e)),
            Err(DbErr::Store(_)) => match m.why {
                Some(Why::Store(e)) => Err(Refused::Store(e)),
                Some(Why::Write) => Err(Refused::ReadOnly),
                _ => Err(Refused::Closed),
            },
        }
    }

    /// A copy to be, on the new device `dev`, of this snapshot.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.snap() && c.next() == Some(Seq::<u8>::empty()),
    {
        self.snap.copier(dev, log)
    }

    /// Copies at most `most` entries more; `true` when all are there.
    pub fn step<E: Disk>(&self, to: &mut Copier<E>, most: usize) -> (r: Result<bool, Stop>)
        ensures
            stepped(old(to), final(to), self.snap(), true, r),
            r matches Err(Stop::Source(e)) ==> e is Closed || (e is Read || e is Corrupt) && self.id().faulty,
    {
        if to.is_closed() {
            return Err(Stop::Dest(Error::Closed));
        }
        let from = match to.place() {
            Some(from) => from,
            None => return Ok(true),
        };
        match self.rows(from, None, if most == 0 { 1 } else { most }) {
            Ok(c) => go_on(to, c, Ghost(self.snap())),
            Err(Why::Store(e)) => Err(Stop::Source(read_error(e))),
            Err(_) => Err(Stop::Source(Error::Closed)),
        }
    }

    /// The copy as a SQL database, once it is whole: these tables, durable.
    pub fn finish<E: Disk>(&self, to: Copier<E>) -> (r: Result<Sql<E>, Copier<E>>)
        requires
            to.on_track(),
            to.snap() == self.snap(),
        ensures
            r matches Ok(d) ==> d.inv() && !d.dead() && d.tables() == self.tables(),
            r matches Err(c) ==> c == to && (to.closed() || to.next() is Some),
    {
        self.snap.finish(to)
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
        proof {
            use_type_invariant(self);
        }
        if !self.of.gate.enter() {
            return Err(Why::Closed);
        }
        let h = self.of.lock.acquire_read();
        let r = match look_in(h.borrow(), &self.snap, &self.tok, Ghost(self.of.id())) {
            Some((d, t)) => match d.look_chunk(t, from, to, most) {
                Ok(c) => Ok(c),
                Err(e) => Err(why_not(e)),
            },
            None => Err(Why::Closed),
        };
        h.release_read();
        self.of.gate.leave();
        r
    }

    /// Gives the snapshot back.
    pub fn end(self) {
        proof {
            use_type_invariant(&self);
        }
        let Reader { of, snap, tok, told } = self;
        of.leave(Free { c: snap.number(), tok });
    }
}

/// `execute_stmt`, away from what `Reader` is.
fn asked<M: OrderedMap>(m: &mut M, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        db_query::exec::ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
{
    db_query::exec::execute_stmt(m, q, params, Ghost(db)).0
}

} // verus!
