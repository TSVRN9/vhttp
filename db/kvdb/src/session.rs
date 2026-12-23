//! A SQL database: connections that run statements, with BEGIN, COMMIT and ROLLBACK, on `db::Db`. `Sql::theorem` is the claim
//! over the whole stack; `Sql::run` says what each statement does. Only `create` and `open` ask for more than `inv()`.
//!
//! * A statement outside a transaction is one by itself, on disk before the call returns.
//! * A statement answered with an error of SQL changes nothing, and an open transaction goes on. When the store fails in a
//!   statement, the transaction is rolled back, and until ROLLBACK or COMMIT every statement of that connection is refused, so
//!   that none runs outside the transaction it was meant for.
//! * At COMMIT, when others that wrote have committed since the BEGIN, the statements are run once more on what is committed now. If each gets
//!   the answer it got, the transaction commits, as if it had come after the others; if one does not, `Conflict`. So writers of different rows do
//!   not disturb each other, nor two that change one row without looking at it. A transaction that wrote nothing never conflicts, and a statement
//!   that failed wrote nothing; but the error is an answer like any other. The price: an open transaction keeps its statements and a copy of their
//!   answers (`kept`), at most what `set_limit` allows (past that, one that only read keeps nothing and may go on reading), and a commit after others runs each statement once more (`priced`).
//! * `connect` never fails and a connection is never given back: a client that leaves inside a transaction should send ROLLBACK, or
//!   old versions stay in memory. One thread at a time; for many, `many` and `db_guard::sql`.
//! * `run` needs `inv()`, which every call keeps: a caller in plain Rust has it unless a device panicked inside a call and the panic was
//!   caught. Then the `Sql` must not be used again.
//! * The log has the transactions of BEGIN and COMMIT and the statements that ran alone; what a statement answered is also in `run`'s own
//!   clause (`answered`). Each `open` begins a new log.
pub mod adopt;
pub mod copy;
pub mod many;
pub mod told;

use crate::again::*;
#[cfg(verus_only)]
use crate::db::*;
use crate::db::{create_as, open, open_known, Db};
#[cfg(verus_only)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::script::*;
#[allow(unused_imports)]
use crate::text::*;
#[cfg(verus_only)]
use crate::sql::*;
use crate::stmt::*;
use crate::weight::*;
use db_disk::disk::Disk;
use db_disk::either::Flushes;
use dbpager::duo::Content;
#[cfg(verus_only)]
use dbpager::duo::{kind_found, kind_kept};
#[cfg(verus_only)]
use db_disk::disk::{steps, Media};
#[cfg(verus_only)]
use dbpager::store::{gave_up, open_calls, sized};
#[cfg(verus_only)]
use dbtree::space::{mass, WORTH};
#[cfg(verus_only)]
use db_disk::part::*;
use db_query::ast::*;
use db_query::change::DbErr;
use db_query::exec::Out;
use db_query::sem::SqlErr;
#[allow(unused_imports)]
use db_query::sem::*;
use db_query::val::*;
#[cfg(verus_only)]
use db_txn::db::{born, frame, same_risk, same_room};
#[allow(unused_imports)]
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::serial::lemma_push;
use dbpager::kv::*;
#[cfg(verus_only)]
use dbpager::refused::fair;
#[cfg(verus_only)]
use dbpager::vol::{checked_calls, gave_up_checked};
use dbpager::vol::{Loan, NotOpened};
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
#[cfg(verus_only)]
use dbspec::serial::after;
use vstd::prelude::*;

verus! {

/// Why a statement has no answer.
#[derive(Debug)]
pub enum Fail {
    /// The statement's own error, as `sem` says.
    Sql(SqlErr),
    /// The transaction has written, and would keep more for its COMMIT than the connection's limit (`Sql::limit`). It is rolled back,
    /// as after an error of the store: a client that was refused an answer has still learned something from it, which a COMMIT could not check.
    Limit,
    /// The store's. `Io`: the database is dead and must be opened again; whether the transaction survived is seen then.
    Store(DbError),
    /// The transaction this belongs to is gone; ROLLBACK ends it.
    RolledBack,
    /// The database is dead.
    Closed,
    /// There is no such connection.
    NoConn,
}

#[derive(Clone, Copy)]
enum State {
    Idle,
    /// In this transaction.
    Open(u64),
    /// In one that is gone.
    Failed,
}

struct Conn {
    state: State,
    /// What the open transaction said and was answered, and how many transactions of the log had committed when it began.
    #[allow(dead_code)]
    script: Ghost<Script>,
    #[allow(dead_code)]
    at: Ghost<nat>,
    /// The script as code, to run it again at the COMMIT if others have committed; `None` in a statement outside a transaction, and in
    /// a transaction that only read, and more than the limit.
    said: Option<Vec<Again>>,
    /// The most that `said` may weigh, and what is left of that.
    limit: usize,
    room: usize,
    /// Whether the open transaction made a statement that can write.
    wrote: bool,
}

/// The limit of a new connection: 64 MiB.
pub const LIMIT: usize = 0x400_0000;

fn idle(state: State, limit: usize) -> (r: Conn)
    ensures
        r == (Conn { state, script: Ghost(Seq::empty()), at: Ghost(0), said: None, limit, room: limit, wrote: false }),
{
    Conn { state, script: Ghost(Seq::empty()), at: Ghost(0), said: None, limit, room: limit, wrote: false }
}

/// The answer that a meaning is.
pub open spec fn answer(w: Res<(SDb, SOut)>) -> Res<SOut> {
    match w {
        Ok(x) => Ok(x.1),
        Err(e) => Err(e),
    }
}

/// A connection, as a client sees it.
pub ghost enum Mode {
    Idle,
    /// In a transaction that began after the first `at` of the log, has said `script`, and sees `sees`.
    Open { at: nat, script: Script, sees: SDb },
    Failed,
}

pub struct Sql<D: Disk> {
    db: Db<D>,
    conns: Vec<Conn>,
    #[allow(dead_code)]
    log: Ghost<Log>,
    #[allow(dead_code)]
    toll: Ghost<Toll>,
    #[allow(dead_code)]
    maybe: Ghost<Option<Script>>,
    #[allow(dead_code)]
    torn: Ghost<Option<SDb>>,
    #[allow(dead_code)]
    late: Ghost<nat>,
}

/// `d` is what the transactions of the log lead to without some of the last `n`.
pub open spec fn among(l: Log, n: nat, d: SDb) -> bool {
    exists|k: int| 0 <= k <= l.done.len() <= k + n && #[trigger] run_all(l.first, l.done.take(k)) == Some(d)
}

/// It stays so when the log grows, by nothing or by one that may be lost too.
proof fn lemma_among(a: Log, n: nat, d: SDb, b: Log, m: nat)
    requires
        among(a, n, d),
        b.first == a.first,
        a.done.is_prefix_of(b.done),
        b.done.len() - a.done.len() + n <= m,
    ensures
        among(b, m, d),
{
    let k = choose|k: int| 0 <= k <= a.done.len() <= k + n && #[trigger] run_all(a.first, a.done.take(k)) == Some(d);
    assert(b.done.take(k) =~= a.done.take(k));
}

/// An open transaction is one of the log's.
spec fn conn_ok<D: Disk>(db: &Db<D>, l: Log, x: Conn) -> bool {
    x.state matches State::Open(t) ==> {
        let (a, b) = (db.snapshot(t as nat), db.seen(t as nat));
        &&& db.active(t as nat)
        &&& is_rel(b)
        &&& x.at@ <= l.done.len()
        &&& run_all(l.first, l.done.take(x.at@ as int)) == Some(rel(a))
        &&& run(rel(a), x.script@) == Some(rel(b))
        &&& x.wrote == did_write(x.script@)
        &&& x.said matches Some(l) ==> is_script(l@, x.script@) && x.room + weight(x.script@) == x.limit
    }
}

/// Only a transaction that cannot be run again keeps nothing: it has written nothing, and its answers are over the limit.
spec fn rests(x: Conn) -> bool {
    x.state is Open && x.said is None ==> !x.wrote && weight(x.script@) > x.limit
}

/// Two connections are not in one transaction.
spec fn apart(x: Conn, y: Conn) -> bool {
    !(x.state matches State::Open(t) && y.state matches State::Open(u) && t == u)
}


/// A connection whose transaction has just begun.
proof fn lemma_new_conn<D: Disk>(db: &Db<D>, l: Log, x: Conn)
    requires
        accounts(l, rel(db.state())),
        is_rel(db.state()),
        x.script@ == Seq::<Said>::empty(),
        x.at@ == l.done.len(),
        !x.wrote,
        x.said matches Some(l) ==> l@.len() == 0 && x.room == x.limit,
        x.state matches State::Open(t) && db.active(t as nat) && db.snapshot(t as nat) == db.state() && db.seen(t as nat)
            == db.state(),
    ensures
        conn_ok(db, l, x),
{
    assert(l.done.take(l.done.len() as int) =~= l.done);
}



impl<D: Disk> Sql<D> {
    /// The database below, for `db::theorem`.
    pub closed spec fn db(&self) -> Db<D> {
        self.db
    }

    /// The committed tables.
    pub open spec fn tables(&self) -> SDb {
        rel(self.db().state())
    }

    pub closed spec fn log(&self) -> Log {
        self.log@
    }

    /// What all statements so far have cost.
    pub closed spec fn toll(&self) -> Toll {
        self.toll@
    }

    /// The most that a transaction on connection `c` may keep in memory, in the bytes of `weight`.
    pub closed spec fn limit(&self, c: int) -> nat {
        self.conns@[c].limit as nat
    }

    /// How much the open transaction on connection `c` keeps in memory of its statements and their answers, to run them again if
    /// others commit first. If that is over the limit it keeps nothing, and can only read (`Fail::Limit`). Outside a transaction
    /// nothing is kept.
    pub open spec fn kept(&self, c: int) -> nat {
        match self.mode(c) {
            Mode::Open { script, .. } if weight(script) <= self.limit(c) => weight(script),
            _ => 0,
        }
    }

    /// What is in memory: `theorem` says that it is what `kept` weighs.
    pub closed spec fn list(&self, c: int) -> Seq<Again> {
        match self.conns@[c].said {
            Some(l) => l@,
            None => Seq::empty(),
        }
    }

    /// The transaction whose commit was in doubt when the store died.
    pub closed spec fn maybe(&self) -> Option<Script> {
        self.maybe@
    }

    /// The device failed while it made the last transaction of the log durable, which its client was told as `Io`: these are
    /// the tables without it.
    pub closed spec fn torn(&self) -> Option<SDb> {
        self.torn@
    }

    /// How many of the last transactions of the log a crash may still take back, the last first: 0 unless `run_lazy` is used.
    pub closed spec fn late(&self) -> nat {
        self.late@
    }

    /// The device, while it is out for a flush.
    pub open spec fn lent(&self) -> Option<Loan<D>> {
        self.db().lent()
    }

    pub open spec fn dead(&self) -> bool {
        self.db().dead()
    }

    pub closed spec fn conns(&self) -> nat {
        self.conns@.len()
    }

    pub closed spec fn mode(&self, c: int) -> Mode {
        let x = self.conns@[c];
        match x.state {
            State::Idle => Mode::Idle,
            State::Open(t) => Mode::Open { at: x.at@, script: x.script@, sees: rel(self.db.seen(t as nat)) },
            State::Failed => Mode::Failed,
        }
    }

    /// The contents `s` are a SQL database: the committed tables, or those with the transaction in doubt, or without the last if
    /// that is the one in doubt; or without some that are `late`.
    pub open spec fn left(&self, s: KvMap) -> bool {
        is_rel(s) && {
            ||| rel(s) == self.tables()
            ||| self.maybe() matches Some(x) && run(self.tables(), x) == Some(rel(s))
            ||| self.torn() == Some(rel(s))
            ||| self.late() > 0 && among(self.log(), self.late(), rel(s))
        }
    }

    pub open spec fn inv(&self) -> bool {
        self.sound() && self.lent() is None
    }

    /// `inv`, but the device may be out for a flush: then transactions may begin and be rolled back, and what is in memory be read.
    pub closed spec fn sound(&self) -> bool {
        &&& self.core()
        &&& forall|i: int| 0 <= i < self.conns@.len() ==> rests(#[trigger] self.conns@[i])
        &&& forall|i: int| 0 <= i < self.conns@.len() && !((#[trigger] self.conns@[i]).state is Open) ==> self.conns@[i].said is None
    }

    /// `inv` but that a statement outside a transaction keeps no list of what it said.
    spec fn core(&self) -> bool {
        &&& self.db.inv()
        &&& is_rel(self.db.state())
        &&& accounts(self.log@, rel(self.db.state()))
        &&& forall|i: int| 0 <= i < self.conns@.len() ==> conn_ok(&self.db, self.log@, #[trigger] self.conns@[i])
        &&& forall|i: int, j: int| 0 <= i < j < self.conns@.len() ==> apart(#[trigger] self.conns@[i], #[trigger] self.conns@[j])
        &&& self.maybe@ is Some ==> self.db.dead()
        &&& self.torn@ matches Some(d) ==> self.db.dead() && self.maybe@ is None && without_last(self.log@, d)
        &&& self.late@ <= self.log@.done.len()
        &&& !self.db.dead() && self.late@ == 0 ==> self.db.waiting() == 0
        &&& !self.db.dead() ==> forall|s: KvMap| #[trigger] self.db.leaves(s) ==> self.left(s)
        &&& forall|r: Option<KvMap>| #[trigger] self.db.hist().last().contains(r) ==> r is Some && self.left(r->0)
    }

    /// The claim, between any two calls: the transactions, one at a time in the order of their commits, explain every answer
    /// that was given and lead to the committed tables; and if the machine stops now, what it finds afterwards can be
    /// opened and is those tables, or, after a commit failed with `Io`, those with that transaction or the ones without it.
    pub proof fn theorem(&self)
        requires
            self.sound(),
        ensures
            accounts(self.log(), self.tables()),
            self.late() <= self.log().done.len(),
            self.maybe() is Some ==> self.dead(),
            self.torn() matches Some(d) ==> self.dead() && self.maybe() is None && without_last(self.log(), d),
            forall|c: int| 0 <= c < self.conns() ==> #[trigger] self.kept(c) <= self.limit(c),
            forall|c: int|
                0 <= c < self.conns() ==> match self.mode(c) {
                    Mode::Open { script, .. } if weight(script) <= self.limit(c) => is_script(#[trigger] self.list(c), script),
                    _ => self.list(c).len() == 0,
                },
            past(&self.db()).len() > 0,
            forall|n: Media| #[trigger] past(&self.db()).last().crashes_to(n) ==> reopens(n, |s: KvMap| self.left(s)),
    {
        self.db.theorem();
        assert forall|c: int| 0 <= c < self.conns() implies match self.mode(c) {
            Mode::Open { script, .. } if weight(script) <= self.limit(c) => is_script(#[trigger] self.list(c), script),
            _ => self.list(c).len() == 0,
        } by {
            assert(conn_ok(&self.db, self.log@, self.conns@[c]));
            assert(rests(self.conns@[c]));
        }
        lemma_past(&self.db);
        let m = device(&self.db).trace.last();
        assert(self.db.hist().last() == recovers_to(m));
        assert forall|n: Media| #[trigger] m.crashes_to(n) implies reopens(n, |s: KvMap| self.left(s)) by {
            lemma_reopens(m, n, |s: KvMap| self.left(s));
        }
    }

    /// How much fits (`dbkv::db::lemma_space`): `s` are the entries of all tables and indexes, as keys and values. A transaction refused with `Full` for its writes `ws`
    /// (`refused`) finds that much in the file.
    pub proof fn lemma_space(&self, s: Seq<(Bytes, Bytes)>)
        requires
            self.inv(),
            !self.dead(),
            is_scan(s, self.db().state(), Seq::empty(), None),
        ensures
            sized(device(&self.db()), self.db().store().kv().log_blocks() as int, self.db().store().kv().total() + 1),
            WORTH * (self.db().store().kv().total() - self.db().spare()) <= mass(s) + WORTH,
            forall|ws: Seq<Write>| #[trigger] self.db().crowds(ws) && !self.db().worn() ==> WORTH * self.db().store().kv().total() <= mass(s)
                + WORTH * (work(self.db().state(), ws) + 1),
    {
        crate::db::lemma_space(&self.db, s);
    }

    // ---- what a call does ----

    /// The other connections, and what the log said before.
    pub open spec fn rest_kept(a: &Self, b: &Self, c: int) -> bool {
        &&& b.conns() == a.conns()
        &&& forall|i: int| 0 <= i < a.conns() && i != c ==> #[trigger] b.mode(i) == a.mode(i)
        &&& forall|i: int| 0 <= i < a.conns() ==> #[trigger] b.limit(i) == a.limit(i)
        &&& grows(a.log(), b.log())
    }

    /// A call from `a`, which is not dead, to `b` commits one transaction at most, and it comes after all others. If the device failed while it was made durable, the
    /// log has it and `torn` the tables without it, or `maybe` has it and the log does not.
    pub open spec fn one_more(a: &Self, b: &Self) -> bool {
        ||| b.log().done == a.log().done && b.torn() is None
        ||| b.log().done.len() > 0 && b.log().done.drop_last() == a.log().done && b.maybe() is None
    }

    /// Why the store failed in a call from `a` to `b`, if it did not say `Conflict`: 2^64 transactions were opened; a statement would
    /// have made an entry too long for the store (`long`); a transaction that ended in this call wrote more than there was room for; or the device may fail, which is what
    /// every other error means, and what `Full` never does. After `Io` the database is dead.
    pub open spec fn because(a: &Self, b: &Self, e: DbError, long: bool) -> bool {
        match e {
            DbError::Full => {
                ||| forall|t: nat| t < u64::MAX ==> #[trigger] born(a.db().history(), t)
                ||| exists|t: nat, ws: Seq<Write>| #[trigger] Self::refused(a, b, t, ws, e)
            },
            DbError::TooBig => long || exists|t: nat, ws: Seq<Write>| #[trigger] Self::refused(a, b, t, ws, e),
            _ => a.db().faulty() && (e is Io ==> b.dead()),
        }
    }

    /// `ws` is what `t` wrote, each key once, and the store has no room for it; if it said `Full`, no pages (`TxnDb::crowds`).
    pub open spec fn refused(a: &Self, b: &Self, t: nat, ws: Seq<Write>, e: DbError) -> bool {
        let c = calls(b.db().history(), t);
        &&& !(status(a.db().history(), t) is Done)
        &&& status(b.db().history(), t) is Done
        &&& forall|i: int, j: int| 0 <= i < j < ws.len() ==> lex_lt((#[trigger] ws[i]).0, (#[trigger] ws[j]).0)
        &&& forall|i: int| 0 <= i < ws.len() ==> wrote(c, (#[trigger] ws[i]).0)
        &&& apply(a.db().state(), ws) == after(a.db().state(), c)
        &&& !a.db().takes(ws)
        &&& e is Full ==> a.db().crowds(ws)
    }

    /// The same reason, for a caller that did something quiet before.
    proof fn lemma_because(a: &Self, m: &Self, b: &Self, t: nat, e: DbError)
        requires
            Self::quiet(a, m),
            !(status(a.db.history(), t) is Done),
            exists|ws: Seq<Write>| #[trigger] Self::refused(m, b, t, ws, e),
        ensures
            exists|t: nat, ws: Seq<Write>| #[trigger] Self::refused(a, b, t, ws, e),
    {
        let ws = choose|ws: Seq<Write>| #[trigger] Self::refused(m, b, t, ws, e);
        assert(m.db.takes(ws) == a.db.takes(ws));
        assert(Self::refused(a, b, t, ws, e));
    }

    /// A crash at any moment of a call from `a` to `b` leaves the tables from before it, or from after it.
    pub open spec fn crash_safe(a: &Self, b: &Self) -> bool {
        let (g, h) = (a.db().hist(), b.db().hist());
        &&& g.len() <= h.len()
        &&& forall|k: int| 0 <= k < g.len() ==> #[trigger] h[k] == g[k]
        &&& forall|k: int, r: Option<KvMap>|
            g.len() <= k < h.len() && #[trigger] h[k].contains(r) ==> r is Some && (a.left(r->0) || b.left(r->0))
    }

    /// The same, of the device.
    pub proof fn lemma_power_in_call(a: &Self, b: &Self, k: int, n: Media)
        requires
            a.sound(),
            b.sound(),
            Self::crash_safe(a, b),
            past(&a.db()).len() <= k < past(&b.db()).len(),
            past(&b.db())[k].crashes_to(n),
        ensures
            reopens(n, |s: KvMap| a.left(s) || b.left(s)),
    {
        lemma_past(&a.db);
        lemma_past(&b.db);
        assert(b.db.hist()[k] == recovers_to(device(&b.db).trace[k]));
        lemma_reopens(device(&b.db).trace[k], n, |s: KvMap| a.left(s) || b.left(s));
    }

    /// How many are `late` after a call: as many as before or none, or one more if it is `lazy` and committed that one. If the device fails while others are late already,
    /// the one that it should make durable is late too.
    pub open spec fn later(a: &Self, b: &Self, lazy: bool) -> bool {
        ||| b.late() == a.late() && (a.late() == 0 || b.log().done == a.log().done)
        ||| b.late() == 0
        ||| (lazy || a.late() > 0 && b.dead()) && b.late() == a.late() + 1 && b.log().done.len() == a.log().done.len() + 1
    }

    /// A call that neither commits nor needs the device: what a crash may leave is the same.
    pub open spec fn calm(a: &Self, b: &Self) -> bool {
        &&& b.lent() == a.lent()
        &&& b.dead() == a.dead()
        &&& b.late() == a.late()
        &&& b.torn() == a.torn()
        &&& b.maybe() == a.maybe()
        &&& b.db().faulty() == a.db().faulty()
        &&& b.db().made() == a.db().made()
    }

    /// Nothing a crash could see.
    spec fn quiet(a: &Self, b: &Self) -> bool {
        &&& b.db.state() == a.db.state()
        &&& b.db.hist() == a.db.hist()
        &&& b.db.dead() == a.db.dead()
        &&& b.db.lent() == a.db.lent()
        &&& same_risk(&a.db, &b.db)
        &&& b.late == a.late
        &&& b.db.faulty() == a.db.faulty()
        &&& b.db.made() == a.db.made()
        &&& same_room(&a.db, &b.db)
        &&& b.maybe == a.maybe
        &&& b.torn == a.torn
    }

    /// The others, below `mode`.
    spec fn aside(a: &Self, b: &Self, c: int) -> bool {
        &&& b.conns@.len() == a.conns@.len()
        &&& forall|i: int| 0 <= i < a.conns@.len() && i != c ==> #[trigger] b.conns@[i] == a.conns@[i]
        &&& b.conns@[c].limit == a.conns@[c].limit
        &&& (a.conns@[c].state is Open || a.conns@[c].said is None) ==> b.conns@[c].state is Open || b.conns@[c].said is None
    }

    /// The connections after a call on `c`.
    proof fn lemma_conns(a: &Self, b: &Self, c: int)
        requires
            a.core(),
            0 <= c < a.conns@.len(),
            b.conns@.len() == a.conns@.len(),
            forall|i: int| 0 <= i < a.conns@.len() && i != c ==> #[trigger] b.conns@[i] == a.conns@[i],
            conn_ok(&b.db, b.log@, b.conns@[c]),
            b.conns@[c].limit == a.conns@[c].limit,
            grows(a.log@, b.log@),
            forall|u: nat| #[trigger]
                a.db.active(u) && !(a.conns@[c].state matches State::Open(t) && t == u) ==> b.db.active(u) && calls(
                    b.db.history(),
                    u,
                ) == calls(a.db.history(), u) && b.db.snapshot(u) == a.db.snapshot(u),
            b.conns@[c].state matches State::Open(t) ==> a.conns@[c].state == State::Open(t) || !a.db.active(t as nat),
        ensures
            forall|i: int| 0 <= i < b.conns@.len() ==> conn_ok(&b.db, b.log@, #[trigger] b.conns@[i]),
            forall|i: int, j: int| 0 <= i < j < b.conns@.len() ==> apart(#[trigger] b.conns@[i], #[trigger] b.conns@[j]),
            Self::rest_kept(a, b, c),
    {
        assert forall|i: int| 0 <= i < a.conns@.len() && i != c implies conn_ok(&b.db, b.log@, #[trigger] b.conns@[i]) && b.mode(i)
            == a.mode(i) by {
            let x = a.conns@[i];
            assert(conn_ok(&a.db, a.log@, x));
            assert(apart(a.conns@[i], a.conns@[c]) || apart(a.conns@[c], a.conns@[i]));
            if let State::Open(t) = x.state {
                assert(a.db.active(t as nat));
                assert(b.db.seen(t as nat) == a.db.seen(t as nat));
                assert(b.log@.done.take(x.at@ as int) =~= a.log@.done.take(x.at@ as int));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < b.conns@.len() implies apart(#[trigger] b.conns@[i], #[trigger] b.conns@[j]) by {
            assert(apart(a.conns@[i], a.conns@[j]));
            assert(conn_ok(&a.db, a.log@, a.conns@[i]) && conn_ok(&a.db, a.log@, a.conns@[j]));
        }
    }

    /// One event of `t` is nothing to the others.
    proof fn lemma_event(a: &Self, b: &Self, t: nat, e: Event)
        requires
            frame(&a.db, &b.db),
            b.db.history() == a.db.history().push(e),
            forall|u: nat| u != t ==> !#[trigger] of(e, u),
        ensures
            forall|u: nat| #[trigger]
                a.db.active(u) && u != t ==> b.db.active(u) && calls(b.db.history(), u) == calls(a.db.history(), u) && b.db.snapshot(u)
                    == a.db.snapshot(u),
    {
        assert forall|u: nat| #[trigger] a.db.active(u) && u != t implies b.db.active(u) && calls(b.db.history(), u) == calls(
            a.db.history(),
            u,
        ) && b.db.snapshot(u) == a.db.snapshot(u) by {
            assert(born(a.db.history(), u));
            assert(!of(e, u));
            lemma_push(a.db.history(), e, u);
        }
    }

    /// A flush is nothing to anyone.
    proof fn lemma_flush(a: &Self, b: &Self)
        requires
            frame(&a.db, &b.db),
            b.db.history() == a.db.history().push(Event::Sync) || b.db.history() == a.db.history(),
        ensures
            forall|u: nat| #[trigger]
                a.db.active(u) ==> b.db.active(u) && calls(b.db.history(), u) == calls(a.db.history(), u) && b.db.snapshot(u)
                    == a.db.snapshot(u),
    {
        assert forall|u: nat| #[trigger] a.db.active(u) implies b.db.active(u) && calls(b.db.history(), u) == calls(
            a.db.history(),
            u,
        ) && b.db.snapshot(u) == a.db.snapshot(u) by {
            assert(born(a.db.history(), u));
            lemma_push(a.db.history(), Event::Sync, u);
        }
    }

    // ---- the steps ----

    /// The connections when only a transaction of nobody came or went.
    proof fn lemma_still(a: &Self, b: &Self)
        requires
            a.core(),
            b.db.inv(),
            Self::quiet(a, b),
            b.conns == a.conns,
            b.log == a.log,
            forall|u: nat| #[trigger]
                a.db.active(u) ==> b.db.active(u) && calls(b.db.history(), u) == calls(a.db.history(), u) && b.db.snapshot(u)
                    == a.db.snapshot(u),
        ensures
            b.core(),
    {
        assert forall|i: int| 0 <= i < b.conns@.len() implies conn_ok(&b.db, b.log@, #[trigger] b.conns@[i]) by {
            assert(conn_ok(&a.db, a.log@, a.conns@[i]));
            if let State::Open(t) = a.conns@[i].state {
                assert(a.db.active(t as nat));
                assert(b.db.seen(t as nat) == a.db.seen(t as nat));
            }
        }
    }

    proof fn lemma_not_started(a: &Self, b: &Self, c: int)
        requires
            a.core(),
            b.db.inv(),
            Self::quiet(a, b),
            frame(&a.db, &b.db),
            b.db.history() == a.db.history(),
            0 <= c < a.conns@.len(),
            a.conns@[c].state is Idle,
            b.conns == a.conns,
            b.log == a.log,
        ensures
            b.core(),
            Self::rest_kept(a, b, c),
            b.mode(c) is Idle,
    {
        Self::lemma_flush(a, b);
        Self::lemma_conns(a, b, c);
    }

    proof fn lemma_started(a: &Self, b: &Self, c: int, t: u64, said: Option<Vec<Again>>)
        requires
            a.core(),
            b.db.inv(),
            Self::quiet(a, b),
            frame(&a.db, &b.db),
            b.db.history() == a.db.history().push(Event::Begin { t: t as nat }),
            status(a.db.history(), t as nat) is Unborn,
            b.db.active(t as nat),
            b.db.snapshot(t as nat) == a.db.state(),
            b.db.seen(t as nat) == a.db.state(),
            0 <= c < a.conns@.len(),
            a.conns@[c].state is Idle,
            b.conns@ == a.conns@.update(
                c,
                Conn { state: State::Open(t), at: Ghost(a.log@.done.len()), said, ..b.conns@[c] },
            ),
            b.conns@[c].script@ == Seq::<Said>::empty(),
            !b.conns@[c].wrote,
            b.conns@[c].limit == a.conns@[c].limit,
            b.conns@[c].room == b.conns@[c].limit,
            b.log == a.log,
            said matches Some(l) ==> l@.len() == 0,
        ensures
            b.core(),
            Self::rest_kept(a, b, c),
            b.mode(c) == (Mode::Open { at: a.log@.done.len(), script: Seq::empty(), sees: a.tables() }),
    {
        lemma_new_conn(&b.db, b.log@, b.conns@[c]);
        Self::lemma_event(a, b, t as nat, Event::Begin { t: t as nat });
        Self::lemma_conns(a, b, c);
    }

    /// Begins a transaction on connection `c`.
    fn start(&mut self, c: usize, keep: bool) -> (r: Result<u64, DbError>)
        requires
            old(self).core(),
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Idle,
        ensures
            final(self).core(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).log == old(self).log,
            r matches Ok(t) ==> final(self).conns@[c as int].state == State::Open(t) && final(self).mode(c as int) == (Mode::Open {
                at: old(self).log@.done.len(),
                script: Seq::empty(),
                sees: old(self).tables(),
            }) && final(self).db.snapshot(t as nat) == final(self).db.state(),
            r matches Ok(t) ==> final(self).db.newest(t as nat) && status(old(self).db.history(), t as nat) is Unborn,
            r is Ok ==> final(self).conns@[c as int].said is Some == keep,
            final(self).toll == old(self).toll,
            Self::aside(old(self), final(self), c as int),
            r matches Err(e) ==> e is Full && final(self).mode(c as int) is Idle && forall|t: nat|
                t < u64::MAX ==> #[trigger] born(old(self).db.history(), t),
    {
        proof {
            self.lemma_inv(c as int);
        }
        let r = self.db.begin();
        match r {
            Err(e) => {
                proof {
                    Self::lemma_not_started(old(self), self, c as int);
                }
                Err(e)
            },
            Ok(t) => {
                let said = if keep {
                    Some(Vec::new())
                } else {
                    None
                };
                let ghost l = said;
                let mut z = idle(State::Open(t), self.conns[c].limit);
                z.at = Ghost(self.log@.done.len());
                z.said = said;
                self.conns.set(c, z);
                proof {
                    Self::lemma_started(old(self), self, c as int, t, l);
                }
                Ok(t)
            },
        }
    }

    /// Takes connection `c` out of the transaction `t`, which has just ended without a change, and records what it said.
    fn close(&mut self, c: usize, t: u64, state: State, Ghost(a): Ghost<Self>)
        requires
            a.core(),
            c < a.conns@.len(),
            a.conns@[c as int].state == State::Open(t),
            old(self).conns == a.conns,
            old(self).log == a.log,
            old(self).maybe@ is Some ==> old(self).db.dead(),
            old(self).torn@ matches Some(d) ==> old(self).db.dead() && old(self).maybe@ is None && without_last(a.log@, d),
            old(self).late@ == a.late@,
            old(self).db.inv(),
            old(self).db.state() == a.db.state(),
            old(self).late@ <= a.log@.done.len(),
            !old(self).db.dead() && old(self).late@ == 0 ==> old(self).db.waiting() == 0,
            !old(self).db.dead() ==> forall|s: KvMap| #[trigger] old(self).db.leaves(s) ==> old(self).left(s),
            forall|r: Option<KvMap>| #[trigger] old(self).db.hist().last().contains(r) ==> r is Some && old(self).left(r->0),
            forall|u: nat| #[trigger]
                a.db.active(u) && u != t ==> old(self).db.active(u) && calls(old(self).db.history(), u) == calls(
                    a.db.history(),
                    u,
                ) && old(self).db.snapshot(u) == a.db.snapshot(u),
            !(state is Open),
        ensures
            final(self).core(),
            Self::rest_kept(&a, final(self), c as int),
            final(self).db == old(self).db,
            final(self).maybe == old(self).maybe,
            final(self).torn == old(self).torn,
            final(self).late == old(self).late,
            final(self).toll == old(self).toll,
            final(self).conns@[c as int].state == state,
            Self::aside(&a, final(self), c as int),
            final(self).log@ == (Log { others: a.log@.others.push((a.conns@[c as int].at@, a.conns@[c as int].script@)), ..a.log@ }),
    {
        let ghost x = self.conns@[c as int];
        self.log = Ghost(Log { others: self.log@.others.push((x.at@, x.script@)), ..self.log@ });
        let limit = self.conns[c].limit;
        self.conns.set(c, idle(state, limit));
        proof {
            assert(conn_ok(&a.db, a.log@, a.conns@[c as int]));
            lemma_other(a.log@, rel(a.db.state()), x.at@, x.script@);
            Self::lemma_conns(&a, self, c as int);
        }
    }

    /// Rolls `t` back.
    fn give_up(&mut self, c: usize, t: u64, state: State)
        requires
            old(self).core(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            !(state is Open),
        ensures
            final(self).core(),
            Self::quiet(old(self), final(self)),
            final(self).toll == old(self).toll,
            Self::rest_kept(old(self), final(self), c as int),
            final(self).conns@[c as int].state == state,
            Self::aside(old(self), final(self), c as int),
            final(self).log@ == (Log {
                others: old(self).log@.others.push((old(self).conns@[c as int].at@, old(self).conns@[c as int].script@)),
                ..old(self).log@
            }),
    {
        proof {
            assert(conn_ok(&self.db, self.log@, self.conns@[c as int]));
        }
        self.db.abort(t);
        proof {
            Self::lemma_event(old(self), self, t as nat, Event::Abort { t: t as nat });
        }
        self.close(c, t, state, Ghost(*old(self)));
    }

    /// What is left of connection `c`'s limit when it also keeps this; `None` if it is too much, or it keeps nothing already.
    fn left_for(&self, c: usize, sql: &[u8], params: &Vec<Value>, out: Result<&Out, SqlErr>, Ghost(y): Ghost<Said>) -> (r: Option<usize>)
        requires
            c < self.conns@.len(),
            y.sql == sql@,
            y.params == vals(params@),
            y.out == (match out {
                Ok(o) => Ok::<SOut, SqlErr>(o@),
                Err(e) => Err::<SOut, SqlErr>(e),
            }),
        ensures
            self.conns@[c as int].said is Some ==> leaves(r, self.conns@[c as int].room, said_weight(y)),
            self.conns@[c as int].said is None ==> r is None,
    {
        let x = &self.conns[c];
        if x.said.is_none() {
            return None;
        }
        weigh(x.room, sql, params, &out, Ghost(y))
    }

    /// Writes down what connection `c` has said and was answered; with no room for it, forgets all that was written down.
    fn note(&mut self, c: usize, sql: &[u8], params: &Vec<Value>, out: Result<&Out, SqlErr>, room: Option<usize>, Ghost(y): Ghost<Said>)
        requires
            c < old(self).conns@.len(),
            old(self).conns@[c as int].said matches Some(l) ==> is_script(l@, old(self).conns@[c as int].script@),
            y.sql == sql@,
            y.params == vals(params@),
            y.out == (match out {
                Ok(o) => Ok::<SOut, SqlErr>(o@),
                Err(e) => Err::<SOut, SqlErr>(e),
            }),
        ensures
            *final(self) == (Sql { conns: final(self).conns, ..*old(self) }),
            Self::aside(old(self), final(self), c as int),
            ({
                let (x, z) = (old(self).conns@[c as int], final(self).conns@[c as int]);
                &&& z.state == x.state && z.at == x.at && z.script@ == x.script@.push(y)
                &&& z.said is Some == (x.said is Some && room is Some)
                &&& z.said matches Some(l) ==> is_script(l@, z.script@)
                &&& z.said is Some ==> Some(z.room) == room
                &&& z.wrote == (x.wrote || can_write(y))
            }),
    {
        let ghost x = self.conns@[c as int];
        let mut z = idle(State::Idle, 0);
        self.conns.set_and_swap(c, &mut z);
        z.script = Ghost(x.script@.push(y));
        z.wrote = z.wrote || matches!(out, Ok(Out::Done | Out::Count(_) | Out::Returned(..)));
        if let (Some(l), Some(room)) = (z.said.take(), room) {
            z.room = room;
            let mut l = l;
            let out = match out {
                Ok(o) => Ok(copy_out(o)),
                Err(e) => Err(e),
            };
            l.push(Again { sql: copy_bytes(sql), params: copy_row(params), out });
            z.said = Some(l);
        }
        self.conns.set_and_swap(c, &mut z);
    }

    /// Runs a statement in `t`.
    fn step(&mut self, c: usize, t: u64, q: Option<Stmt>, params: &Vec<Value>, go_on: bool, sql: &[u8]) -> (r: Result<Out, Fail>)
        requires
            old(self).core(),
            old(self).db.lent() is None,
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            reads_as(sql@, q),
            if go_on {
                rests(old(self).conns@[c as int])
            } else {
                old(self).conns@[c as int].said is None
            },
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).core(),
            final(self).db.lent() is None,
            Self::aside(old(self), final(self), c as int),
            go_on ==> rests(final(self).conns@[c as int]),
            final(self).conns@[c as int].state is Open ==> final(self).db.newest(t as nat) == old(self).db.newest(t as nat),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).conns@[c as int].state is Failed ==> final(self).log@ == (Log {
                others: old(self).log@.others.push((old(self).conns@[c as int].at@, old(self).conns@[c as int].script@)),
                ..old(self).log@
            }),
            final(self).log@.done == old(self).log@.done,
            within(old(self).toll@, final(self).toll@, 1, costs(sql@, vals(params@), rel(old(self).db.seen(t as nat)))),
            ({
                let d = rel(old(self).db.seen(t as nat));
                let want = means(sql@, vals(params@), d);
                let x = old(self).conns@[c as int];
                let y = final(self).conns@[c as int];
                match r {
                    Ok(o) => {
                        &&& want matches Ok(w) && w.1 == o@ && rel(final(self).db.seen(t as nat)) == w.0
                        &&& y.state == State::Open(t) && y.at == x.at
                        &&& y.script@ == x.script@.push(Said { sql: sql@, params: vals(params@), out: Ok(o@) })
                        &&& final(self).db.snapshot(t as nat) == old(self).db.snapshot(t as nat)
                        &&& final(self).log == old(self).log
                    },
                    Err(Fail::Sql(e)) => {
                        &&& want == Err::<(SDb, SOut), SqlErr>(e)
                        &&& rel(final(self).db.seen(t as nat)) == d
                        &&& y.state == State::Open(t) && y.at == x.at
                        &&& y.script@ == x.script@.push(Said { sql: sql@, params: vals(params@), out: Err(e) })
                        &&& final(self).db.snapshot(t as nat) == old(self).db.snapshot(t as nat)
                        &&& final(self).log == old(self).log
                    },
                    Err(Fail::Limit) => {
                        let s = x.script@.push(Said { sql: sql@, params: vals(params@), out: answer(want) });
                        y.state is Failed && go_on && weight(s) > x.limit && did_write(s)
                    },
                    Err(Fail::Store(e)) => y.state is Failed && {
                        ||| e is TooBig && too_long(sql@, vals(params@), d)
                        ||| (e is Read || e is Corrupt) && old(self).db.faulty()
                    },
                    _ => false,
                }
            }),
    {
        let ghost a = *self;
        let ghost x = self.conns@[c as int];
        let ghost d = rel(self.db.seen(t as nat));
        proof {
            assert(conn_ok(&self.db, self.log@, x));
        }
        let r = statement(&mut self.db, t, &q, params, go_on, Ghost(sql@), &mut self.toll);
        proof {
            assert forall|u: nat| #[trigger] a.db.active(u) && u != t implies self.db.active(u) && calls(self.db.history(), u)
                == calls(a.db.history(), u) && self.db.snapshot(u) == a.db.snapshot(u) by {
                lemma_rest_same(&a.db, &self.db, t as nat, u);
            }
            lemma_rest_same(&a.db, &self.db, t as nat, t as nat);
        }
        let ghost s0 = rel(a.db.snapshot(t as nat));
        let ghost want = answer(means(sql@, vals(params@), d));
        let ghost y = Said { sql: sql@, params: vals(params@), out: want };
        proof {
            lemma_weight(x.script@, y);
            lemma_wrote(x.script@, y);
        }
        let e = match r {
            Ok(o) => {
                let room = self.left_for(c, sql, params, Ok(&o), Ghost(y));
                if room.is_some() || !go_on || !(self.conns[c].wrote || matches!(o, Out::Done | Out::Count(_) | Out::Returned(..))) {
                    self.note(c, sql, params, Ok(&o), room, Ghost(y));
                    proof {
                        lemma_run_say(s0, x.script@, d, sql@, vals(params@), want, rel(self.db.seen(t as nat)));
                        Self::lemma_conns(&a, self, c as int);
                    }
                    return Ok(o);
                }
                Fail::Limit
            },
            Err(DbErr::Sql(e)) => {
                let room = self.left_for(c, sql, params, Err(e), Ghost(y));
                if room.is_some() || !go_on || !self.conns[c].wrote {
                    self.note(c, sql, params, Err(e), room, Ghost(y));
                    proof {
                        lemma_run_say(s0, x.script@, d, sql@, vals(params@), want, d);
                        Self::lemma_conns(&a, self, c as int);
                    }
                    return Err(Fail::Sql(e));
                }
                Fail::Limit
            },
            Err(DbErr::Store(e)) => Fail::Store(e),
        };
        let ghost b = *self;
        self.db.abort(t);
        proof {
            Self::lemma_event(&b, self, t as nat, Event::Abort { t: t as nat });
        }
        self.close(c, t, State::Failed, Ghost(a));
        Err(e)
    }

    /// What a crash may leave when the log is longer by one, which led to `seen`.
    proof fn lemma_left(&self, a: &Self, seen: KvMap)
        requires
            a.core(),
            !a.db.dead(),
            is_rel(seen),
            self.db.state() == seen,
            self.log@.first == a.log@.first,
            self.log@.done.len() == a.log@.done.len() + 1,
            a.log@.done.is_prefix_of(self.log@.done),
            ({
                ||| self.late@ == a.late@ + 1
                ||| self.late@ == 0 && !self.db.dead() && forall|s: KvMap| #[trigger] self.db.leaves(s) ==> s == seen
                ||| a.late@ == 0 && self.torn@ == Some(rel(a.db.state()))
            }),
            forall|s: KvMap| #[trigger] self.db.leaves(s) ==> a.db.leaves(s) || s == seen,
        ensures
            forall|s: KvMap| #[trigger] self.db.leaves(s) ==> self.left(s),
    {
        assert forall|s: KvMap| #[trigger] self.db.leaves(s) implies self.left(s) by {
            if s != seen {
                assert(a.left(s));
                let (l, d) = (a.log@, rel(s));
                assert(l.done.take(l.done.len() as int) =~= l.done);
                if a.late@ == 0 {
                    lemma_synced(&a.db);
                }
                if self.late@ == a.late@ + 1 {
                    assert(among(l, a.late@, d));
                    lemma_among(l, a.late@, d, self.log@, self.late@);
                }
            }
        }
    }

    /// Commits `t`, whose snapshot is the committed state or which only read; on disk when this returns `Ok`, unless `lazy`.
    fn finish(&mut self, c: usize, t: u64, lazy: bool) -> (r: Result<(), DbError>)
        requires
            old(self).core(),
            old(self).db.lent() is None,
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            old(self).db.newest(t as nat) || old(self).db.reads_only(t as nat),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).core(),
            final(self).db.lent() is None,
            Self::later(old(self), final(self), lazy),
            final(self).toll == old(self).toll,
            Self::rest_kept(old(self), final(self), c as int),
            Self::aside(old(self), final(self), c as int),
            Self::one_more(old(self), final(self)),
            Self::crash_safe(old(self), final(self)),
            final(self).conns@[c as int].state is Idle,
            ({
                let (a, b) = (*old(self), *final(self));
                let x = a.conns@[c as int];
                let sees = rel(a.db.seen(t as nat));
                let wrote = a.db.newest(t as nat) && b.tables() == sees && b.log@ == (Log { done: a.log@.done.push(x.script@), ..a.log@ });
                let not = b.tables() == a.tables() && b.log@ == (Log { others: a.log@.others.push((x.at@, x.script@)), ..a.log@ });
                match r {
                    Ok(_) => !b.db.dead() && (wrote || not && sees == rel(a.db.snapshot(t as nat))),
                    Err(e) => {
                        &&& not || b.db.dead() && wrote
                        &&& e is Io ==> a.db.faulty()
                        &&& !(e is Conflict)
                        &&& if e is Full || e is TooBig {
                            exists|ws: Seq<Write>| #[trigger] Self::refused(&a, &b, t as nat, ws, e)
                        } else {
                            a.db.faulty() && (e is Io ==> b.dead())
                        }
                    },
                }
            }),
    {
        let ghost a = *self;
        let ghost x = self.conns@[c as int];
        proof {
            assert(conn_ok(&self.db, self.log@, x));
            self.db.lemma_leaves();
            assert(forall|s: KvMap| #[trigger] a.db.leaves(s) ==> a.left(s));
        }
        let reader = self.db.is_reader(t);
        if !reader {
            proof {
                self.db.lemma_newest(t as nat);
            }
        }
        let r = self.db.commit_lazy(t);
        proof {
            let e = self.db.history().last();
            assert(a.db.history().push(e).last() == e);
            Self::lemma_event(&a, self, t as nat, e);
            self.db.lemma_leaves();
        }
        if reader {
            self.close(c, t, State::Idle, Ghost(a));
            return Ok(());
        }
        let ghost seen = a.db.seen(t as nat);
        match r {
            Err(e) => {
                proof {
                    if e is Full || e is TooBig {
                        let ws = a.db.buffer(t as nat);
                        a.db.lemma_buffer(t as nat);
                        lemma_push(a.db.history(), Event::Abort { t: t as nat }, t as nat);
                        assert(Self::refused(&a, self, t as nat, ws, e));
                    }
                }
                let ghost m = *self;
                if let DbError::Io = e {
                    self.maybe = Ghost(Some(x.script@));
                    assert(run(self.tables(), x.script@) == Some(rel(seen)));
                }
                assert forall|r: Option<KvMap>| #[trigger] self.db.hist().last().contains(r) implies r is Some && self.left(r->0) by {
                    assert(self.db.leaves(r->0));
                    assert(a.db.leaves(r->0) || r->0 == seen);
                }
                let ghost b = *self;
                self.close(c, t, State::Idle, Ghost(a));
                proof {
                    assert forall|k: int, r: Option<KvMap>|
                        a.db.hist().len() <= k < self.db.hist().len() && #[trigger] self.db.hist()[k].contains(r) implies r is Some && (
                    a.left(r->0) || self.left(r->0)) by {
                        assert(b.db.hist()[k].contains(r));
                        assert(a.db.leaves(r->0) || r->0 == seen);
                    }
                }
                proof {
                    if e is Full || e is TooBig {
                        let ws = a.db.buffer(t as nat);
                        assert(Self::refused(&a, &m, t as nat, ws, e));
                        assert(Self::refused(&a, self, t as nat, ws, e));
                    }
                }
                Err(e)
            },
            Ok(()) => {
                let ghost b = *self;
                let r = if lazy {
                    Ok(())
                } else {
                    self.db.sync()
                };
                self.log = Ghost(Log { done: self.log@.done.push(x.script@), ..self.log@ });
                proof {
                    assert forall|k: int, r: Option<KvMap>|
                        a.db.hist().len() <= k < self.db.hist().len() && #[trigger] self.db.hist()[k].contains(r) implies r is Some && (
                    a.db.leaves(r->0) || r->0 == seen) by {
                        if k < b.db.hist().len() {
                            assert(b.db.hist()[k].contains(r));
                        } else {
                            assert(b.db.leaves(r->0));
                        }
                    }
                    self.db.lemma_leaves();
                    lemma_done(a.log@, rel(a.db.state()), x.script@, rel(seen));
                    if lazy || r is Err && a.late@ > 0 {
                        self.late@ = a.late@ + 1;
                    } else if r is Ok {
                        self.late@ = 0;
                    } else {
                        self.torn@ = Some(rel(a.db.state()));
                    }
                    if !lazy {
                        Self::lemma_flush(&b, self);
                    }
                    self.lemma_left(&a, seen);
                }
                let limit = self.conns[c].limit;
                self.conns.set(c, idle(State::Idle, limit));
                proof {
                    Self::lemma_conns(&a, self, c as int);
                }
                match r {
                    Ok(()) => Ok(()),
                    Err(_) => Err(DbError::Io),
                }
            },
        }
    }

    /// Others have committed since `t` began: runs its statements again in a new transaction, which is as `t` was if every
    /// answer is the same. If one is not, `t` cannot come after the others, and is rolled back.
    fn renew(&mut self, c: usize, t: u64) -> (r: Result<u64, DbError>)
        requires
            old(self).core(),
            old(self).db.lent() is None,
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            old(self).conns@[c as int].said is Some,
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).core(),
            final(self).db.lent() is None,
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            Self::aside(old(self), final(self), c as int),
            within(
                old(self).toll@,
                final(self).toll@,
                old(self).conns@[c as int].script@.len(),
                run_cost(old(self).tables(), old(self).conns@[c as int].script@),
            ),
            ({
                let (a, b) = (*old(self), *final(self));
                let (x, y) = (a.conns@[c as int], b.conns@[c as int]);
                match r {
                    Ok(u) => {
                        &&& y.state == State::Open(u) && y.script == x.script && y.at@ == a.log@.done.len()
                        &&& b.log == a.log
                        &&& b.db.newest(u as nat)
                        &&& run(a.tables(), x.script@) == Some(rel(b.db.seen(u as nat)))
                        &&& status(a.db.history(), u as nat) is Unborn
                    },
                    Err(e) => {
                        &&& y.state is Idle
                        &&& b.log@ == (Log { others: a.log@.others.push((x.at@, x.script@)), ..a.log@ })
                        &&& e is Conflict ==> run(a.tables(), x.script@) is None
                        &&& !(e is Conflict) ==> Self::because(&a, &b, e, some_too_long(a.tables(), x.script@))
                        &&& e is Io ==> a.db.faulty()
                    },
                }
            }),
    {
        let ghost a = *self;
        let ghost x = self.conns@[c as int];
        proof {
            assert(conn_ok(&self.db, self.log@, x));
        }
        let u = match self.db.begin() {
            Ok(u) => u,
            Err(e) => {
                proof {
                    Self::lemma_flush(&a, self);
                    Self::lemma_still(&a, self);
                }
                self.give_up(c, t, State::Idle);
                return Err(e);
            },
        };
        let ghost b = *self;
        let r = match &self.conns[c].said {
            Some(l) => again(&mut self.db, u, l, Ghost(x.script@), &mut self.toll),
            None => Ok(false),
        };
        let ghost m = *self;
        proof {
            Self::lemma_event(&a, &b, u as nat, Event::Begin { t: u as nat });
            lemma_rest_same(&b.db, &m.db, u as nat, u as nat);
            assert forall|v: nat| #[trigger] a.db.active(v) implies v != u && m.db.active(v) && calls(m.db.history(), v) == calls(
                a.db.history(),
                v,
            ) && m.db.snapshot(v) == a.db.snapshot(v) by {
                assert(b.db.active(v));
                lemma_rest_same(&b.db, &m.db, u as nat, v);
            }
        }
        let e = match r {
            Ok(true) => {
                self.db.abort(t);
                let mut z = idle(State::Idle, 0);
                self.conns.set_and_swap(c, &mut z);
                z.state = State::Open(u);
                z.at = Ghost(self.log@.done.len());
                self.conns.set_and_swap(c, &mut z);
                proof {
                    Self::lemma_event(&m, self, t as nat, Event::Abort { t: t as nat });
                    assert(m.db.active(u as nat));
                    assert(self.log@.done.take(self.log@.done.len() as int) =~= self.log@.done);
                    Self::lemma_conns(&a, self, c as int);
                }
                return Ok(u);
            },
            Ok(false) => DbError::Conflict,
            Err(e) => e,
        };
        self.db.abort(u);
        proof {
            Self::lemma_event(&m, self, u as nat, Event::Abort { t: u as nat });
            Self::lemma_still(&a, self);
        }
        self.give_up(c, t, State::Idle);
        Err(e)
    }

    /// Commits `t`, on disk when this returns `Ok`, unless `lazy`. Its statements run once more at most.
    fn commit(&mut self, c: usize, t: u64, lazy: bool) -> (r: Result<(), DbError>)
        requires
            old(self).core(),
            old(self).db.lent() is None,
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            rests(old(self).conns@[c as int]),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).core(),
            final(self).db.lent() is None,
            Self::later(old(self), final(self), lazy),
            Self::rest_kept(old(self), final(self), c as int),
            Self::aside(old(self), final(self), c as int),
            Self::one_more(old(self), final(self)),
            Self::crash_safe(old(self), final(self)),
            final(self).conns@[c as int].state is Idle,
            within(
                old(self).toll@,
                final(self).toll@,
                old(self).conns@[c as int].script@.len(),
                run_cost(old(self).tables(), old(self).conns@[c as int].script@),
            ),
            ({
                let (a, b) = (*old(self), *final(self));
                let x = a.conns@[c as int];
                let wrote = run(a.tables(), x.script@) == Some(b.tables()) && b.log@ == (Log { done: a.log@.done.push(x.script@), ..a.log@ });
                let not = |n: nat| b.tables() == a.tables() && b.log@ == (Log { others: a.log@.others.push((n, x.script@)), ..a.log@ });
                match r {
                    Ok(_) => !b.db.dead() && {
                        ||| wrote
                        ||| not(x.at@) && rel(a.db.seen(t as nat)) == rel(a.db.snapshot(t as nat))
                        ||| not(a.log@.done.len()) && run(a.tables(), x.script@) == Some(a.tables())
                    },
                    Err(e) => {
                        &&& not(x.at@) || not(a.log@.done.len()) || b.db.dead() && wrote
                        &&& e is Io ==> a.db.faulty()
                        &&& e is Conflict ==> run(a.tables(), x.script@) is None && did_write(x.script@)
                        &&& !(e is Conflict) ==> Self::because(&a, &b, e, some_too_long(a.tables(), x.script@))
                    },
                }
            }),
            !did_write(old(self).conns@[c as int].script@) ==> final(self).toll == old(self).toll,
    {
        let ghost a = *self;
        proof {
            assert(conn_ok(&self.db, self.log@, self.conns@[c as int]));
        }
        if !self.conns[c].wrote {
            proof {
                lemma_only_read(rel(self.db.snapshot(t as nat)), self.conns@[c as int].script@);
            }
            self.give_up(c, t, State::Idle);
            return Ok(());
        }
        if self.db.is_reader(t) || self.db.is_newest(t) {
            return self.finish(c, t, lazy);
        }
        let u = self.renew(c, t)?;
        let ghost m = *self;
        proof {
            assert(conn_ok(&self.db, self.log@, self.conns@[c as int]));
            self.db.lemma_newest(u as nat);
        }
        let r = self.finish(c, u, lazy);
        proof {
            assert(forall|s: KvMap| #[trigger] m.left(s) == a.left(s));
            if r is Err && (r->Err_0 is Full || r->Err_0 is TooBig) {
                Self::lemma_because(&a, &m, self, u as nat, r->Err_0);
            }
        }
        r
    }

    /// A statement outside a transaction: one by itself.
    fn alone(&mut self, c: usize, q: Option<Stmt>, params: &Vec<Value>, sql: &[u8], lazy: bool) -> (r: Result<Out, Fail>)
        requires
            old(self).core(),
            old(self).db.lent() is None,
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Idle,
            reads_as(sql@, q),
            !(word(sql@) is Begin),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).core(),
            final(self).db.lent() is None,
            Self::later(old(self), final(self), lazy),
            Self::rest_kept(old(self), final(self), c as int),
            Self::aside(old(self), final(self), c as int),
            final(self).conns@[c as int].state is Idle,
            Self::one_more(old(self), final(self)),
            Self::crash_safe(old(self), final(self)),
            Self::answered(old(self), final(self), c as int, sql@, vals(params@), r),
            within(old(self).toll@, final(self).toll@, 1, costs(sql@, vals(params@), old(self).tables())),
    {
        let ghost a = *self;
        let t = match self.start(c, false) {
            Ok(t) => t,
            Err(e) => return Err(Fail::Store(e)),
        };
        let r = self.step(c, t, q, params, false, sql);
        match r {
            Err(Fail::Sql(e)) => {
                self.give_up(c, t, State::Idle);
                Err(Fail::Sql(e))
            },
            Err(e) => {
                self.reset(c);
                Err(e)
            },
            Ok(o) => {
                let ghost b = *self;
                match self.finish(c, t, lazy) {
                    Ok(()) => Ok(o),
                    Err(e) => {
                        proof {
                            assert(forall|s: KvMap| #[trigger] b.left(s) == a.left(s));
                            if e is Full || e is TooBig {
                                Self::lemma_because(&a, &b, self, t as nat, e);
                            }
                        }
                        Err(Fail::Store(e))
                    },
                }
            },
        }
    }

    /// The transaction of connection `c` is gone, and its client knows.
    fn reset(&mut self, c: usize)
        requires
            old(self).core(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Failed,
        ensures
            final(self).core(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).log == old(self).log,
            final(self).toll == old(self).toll,
            final(self).conns@[c as int].state is Idle,
            Self::aside(old(self), final(self), c as int),
    {
        let limit = self.conns[c].limit;
        self.conns.set(c, idle(State::Idle, limit));
        proof {
            Self::lemma_conns(old(self), self, c as int);
        }
    }

    // ---- the calls ----

    /// What the answer `r` to `sql` on connection `c` says, in a call from `a` to `b`.
    pub open spec fn answered(a: &Self, b: &Self, c: int, sql: Seq<u8>, params: Seq<SVal>, r: Result<Out, Fail>) -> bool {
        let said = |out: Res<SOut>| Said { sql, params, out };
        // a statement outside a transaction, that changed nothing, is a transaction which began after all that had committed
        let by_itself = |x: Said| b.log() == (Log { others: a.log().others.push((a.log().done.len(), seq![x])), ..a.log() });
        match a.mode(c) {
            Mode::Idle => if word(sql) is Begin {
                &&& b.tables() == a.tables()
                &&& b.log() == a.log()
                &&& match r {
                    Ok(o) => o is Done && b.mode(c) == (Mode::Open { at: a.log().done.len(), script: Seq::empty(), sees: a.tables() }),
                    Err(e) => e == Fail::Store(DbError::Full) && b.mode(c) is Idle && forall|t: nat|
                        t < u64::MAX ==> #[trigger] born(a.db().history(), t),
                }
            } else {
                &&& b.mode(c) is Idle
                &&& match r {
                    // not dead: it is on the drive (`theorem`)
                    Ok(o) => !b.dead() && means(sql, params, a.tables()) == Ok::<(SDb, SOut), SqlErr>((b.tables(), o@)) && {
                        ||| b.log() == (Log { done: a.log().done.push(seq![said(Ok(o@))]), ..a.log() })
                        ||| b.tables() == a.tables() && by_itself(said(Ok(o@)))
                    },
                    Err(Fail::Sql(e)) => means(sql, params, a.tables()) == Err::<(SDb, SOut), SqlErr>(e) && b.tables()
                        == a.tables() && by_itself(said(Err(e))),
                    // `Io` after the commit went through: the tables have it, and nothing more can be done until a reopen
                    Err(Fail::Store(e)) => {
                        &&& b.tables() == a.tables() || b.dead() && (means(sql, params, a.tables()) matches Ok(w) && b.tables() == w.0)
                        &&& !(e is Conflict)
                        &&& Self::because(a, b, e, too_long(sql, params, a.tables()))
                    },
                    Err(_) => false,
                }
            },
            Mode::Open { at, script, sees } => if word(sql) is Commit {
                // the statements, one after the other on the tables as they are now, get the same answers and lead to `b`; if nothing
                // was committed since the BEGIN, that is what the client saw
                let wrote = run(a.tables(), script) == Some(b.tables()) && (at == a.log().done.len() ==> b.tables() == sees) && b.log()
                    == (Log { done: a.log().done.push(script), ..a.log() });
                let not = |n: nat| b.tables() == a.tables() && b.log() == (Log { others: a.log().others.push((n, script)), ..a.log() });
                &&& b.mode(c) is Idle
                &&& match r {
                    // it wrote; or it only read; or, run now, it changes nothing
                    Ok(o) => o is Done && !b.dead() && {
                        ||| wrote
                        ||| not(at) && run_all(a.log().first, a.log().done.take(at as int)) == Some(sees)
                        ||| not(a.log().done.len()) && run(a.tables(), script) == Some(a.tables())
                    },
                    Err(Fail::Store(x)) => {
                        &&& not(at) || not(a.log().done.len()) || b.dead() && wrote
                        // the one reason for a conflict: it wrote, and now the client would be told something else
                        &&& x is Conflict ==> run(a.tables(), script) is None && did_write(script)
                        &&& !(x is Conflict) ==> Self::because(a, b, x, some_too_long(a.tables(), script))
                        &&& x is Io ==> a.db().faulty()
                    },
                    Err(_) => false,
                }
            } else if word(sql) is Rollback {
                &&& b.tables() == a.tables()
                &&& b.log() == (Log { others: a.log().others.push((at, script)), ..a.log() })
                &&& b.mode(c) is Idle
                &&& r matches Ok(o) && o is Done
            } else {
                &&& b.tables() == a.tables()
                &&& b.log() == if b.mode(c) is Open {
                    a.log()
                } else {
                    Log { others: a.log().others.push((at, script)), ..a.log() }
                }
                &&& match r {
                    Ok(o) => means(sql, params, sees) matches Ok(w) && w.1 == o@ && b.mode(c) == (Mode::Open {
                        at,
                        script: script.push(said(Ok(o@))),
                        sees: w.0,
                    }),
                    Err(Fail::Sql(e)) => means(sql, params, sees) == Err::<(SDb, SOut), SqlErr>(e) && b.mode(c) == (Mode::Open {
                        at,
                        script: script.push(said(Err(e))),
                        sees,
                    }),
                    // it has written, now or before, and keeping this too would be over the limit; so who only reads never meets it
                    Err(Fail::Limit) => {
                        let all = script.push(said(answer(means(sql, params, sees))));
                        b.mode(c) is Failed && did_write(all) && weight(all) > a.limit(c)
                    },
                    Err(e) => (e matches Fail::Store(x) && Self::because(a, b, x, too_long(sql, params, sees))) && b.mode(c) is Failed,
                }
            },
            Mode::Failed => {
                &&& b.tables() == a.tables()
                &&& b.log() == a.log()
                &&& if word(sql) is Rollback {
                    b.mode(c) is Idle && (r matches Ok(o) && o is Done)
                } else {
                    r == Err::<Out, Fail>(Fail::RolledBack) && if word(sql) is Commit {
                        b.mode(c) is Idle
                    } else {
                        b.mode(c) is Failed
                    }
                }
            },
        }
    }

    /// What a call costs at most, `db_query::cost` saying what a statement does: the statement once; or, at a COMMIT, each statement of the
    /// transaction once more, on the tables of that moment, and none after the first whose answer is another. No call runs one
    /// more often than that, and none runs one but these.
    pub open spec fn priced(a: &Self, b: &Self, c: int, sql: Seq<u8>, params: Seq<SVal>) -> bool {
        match (a.mode(c), word(sql)) {
            (Mode::Idle, Word::Begin) | (Mode::Open { .. }, Word::Rollback) | (Mode::Failed, _) => b.toll() == a.toll(),
            (Mode::Idle, _) => within(a.toll(), b.toll(), 1, costs(sql, params, a.tables())),
            (Mode::Open { script, .. }, Word::Commit) => if did_write(script) {
                within(a.toll(), b.toll(), script.len(), run_cost(a.tables(), script))
            } else {
                b.toll() == a.toll()
            },
            (Mode::Open { sees, .. }, _) => within(a.toll(), b.toll(), 1, costs(sql, params, sees)),
        }
    }

    /// The answer is never `Limit` when it need not be: with `answered`, `Limit` comes exactly when the transaction has written and
    /// its statements and answers weigh more than the limit.
    pub open spec fn within_limit(a: &Self, b: &Self, c: int) -> bool {
        b.mode(c) matches Mode::Open { script, .. } ==> did_write(script) ==> weight(script) <= a.limit(c)
    }

    /// Runs the text of one statement on connection `c`; `params` are the values of `$1`, `$2` and so on.
    pub fn run(&mut self, c: usize, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).inv(),
            Self::later(old(self), final(self), false),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            if c >= old(self).conns() {
                r == Err::<Out, Fail>(Fail::NoConn) && *final(self) == *old(self)
            } else if old(self).dead() {
                r == Err::<Out, Fail>(Fail::Closed) && *final(self) == *old(self)
            } else {
                &&& Self::answered(old(self), final(self), c as int, sql@, vals(params@), r)
                &&& Self::priced(old(self), final(self), c as int, sql@, vals(params@))
                &&& Self::one_more(old(self), final(self))
                &&& Self::within_limit(old(self), final(self), c as int)
            },
    {
        self.run_as(c, sql, params, false)
    }

    /// `run`, but what it commits is not on the drive when it returns: a crash may take it back until the next `sync`, though never without all that committed after it.
    pub fn run_lazy(&mut self, c: usize, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).inv(),
            Self::later(old(self), final(self), true),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            if c >= old(self).conns() {
                r == Err::<Out, Fail>(Fail::NoConn) && *final(self) == *old(self)
            } else if old(self).dead() {
                r == Err::<Out, Fail>(Fail::Closed) && *final(self) == *old(self)
            } else {
                &&& Self::answered(old(self), final(self), c as int, sql@, vals(params@), r)
                &&& Self::priced(old(self), final(self), c as int, sql@, vals(params@))
                &&& Self::one_more(old(self), final(self))
                &&& Self::within_limit(old(self), final(self), c as int)
            },
    {
        self.run_as(c, sql, params, true)
    }

    fn run_as(&mut self, c: usize, sql: &[u8], params: &Vec<Value>, lazy: bool) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
        ensures
            final(self).db().faulty() == old(self).db().faulty(),
            final(self).db().made() == old(self).db().made(),
            final(self).inv(),
            Self::later(old(self), final(self), lazy),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            if c >= old(self).conns() {
                r == Err::<Out, Fail>(Fail::NoConn) && *final(self) == *old(self)
            } else if old(self).dead() {
                r == Err::<Out, Fail>(Fail::Closed) && *final(self) == *old(self)
            } else {
                &&& Self::answered(old(self), final(self), c as int, sql@, vals(params@), r)
                &&& Self::priced(old(self), final(self), c as int, sql@, vals(params@))
                &&& Self::one_more(old(self), final(self))
                &&& Self::within_limit(old(self), final(self), c as int)
            },
    {
        if c >= self.conns.len() {
            return Err(Fail::NoConn);
        }
        proof {
            self.lemma_inv(c as int);
        }
        if self.db.is_dead() {
            return Err(Fail::Closed);
        }
        let (k, q) = read(sql);
        match self.conns[c].state {
            State::Failed => {
                match k {
                    Kind::Rollback => {
                        self.reset(c);
                        return Ok(Out::Done);
                    },
                    Kind::Commit => {
                        self.reset(c);
                    },
                    _ => {},
                }
                Err(Fail::RolledBack)
            },
            State::Idle => match k {
                Kind::Begin => match self.start(c, true) {
                    Ok(_) => Ok(Out::Done),
                    Err(e) => Err(Fail::Store(e)),
                },
                _ => self.alone(c, q, params, sql, lazy),
            },
            State::Open(t) => match k {
                Kind::Commit => match self.commit(c, t, lazy) {
                    Ok(()) => Ok(Out::Done),
                    Err(e) => Err(Fail::Store(e)),
                },
                Kind::Rollback => {
                    self.give_up(c, t, State::Idle);
                    Ok(Out::Done)
                },
                _ => self.step(c, t, q, params, true, sql),
            },
        }
    }

    /// What `run` needs of the invariant.
    proof fn lemma_inv(&self, c: int)
        requires
            self.core(),
            0 <= c < self.conns@.len(),
        ensures
            self.db.inv(),
            self.conns@[c].state matches State::Open(t) ==> run_all(
                self.log@.first,
                self.log@.done.take(self.conns@[c].at@ as int),
            ) == Some(rel(self.db.snapshot(t as nat))),
    {
        assert(conn_ok(&self.db, self.log@, self.conns@[c]));
    }

    /// Makes all that has committed durable. `Io`: the database is dead, and of what was `late` some may be there when it is opened again.
    pub fn sync(&mut self) -> (r: Result<(), Fail>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            Self::settled(old(self), final(self)),
            Self::crash_safe(old(self), final(self)),
            r is Ok ==> !final(self).dead() && final(self).late() == 0,
            r matches Err(e) ==> final(self).dead() && if old(self).dead() {
                e is Closed && *final(self) == *old(self)
            } else {
                e == Fail::Store(DbError::Io) && final(self).db().faulty()
            },
    {
        if self.db.is_dead() {
            return Err(Fail::Closed);
        }
        let r = self.db.sync();
        proof {
            self.lemma_landed(old(self));
        }
        match r {
            Ok(()) => {
                self.late = Ghost(0);
                proof {
                    self.lemma_settled(old(self));
                }
                Ok(())
            },
            Err(_) => {
                proof {
                    self.lemma_settled(old(self));
                }
                Err(Fail::Store(DbError::Io))
            },
        }
    }

    /// Nothing changed but what a crash may take back.
    pub open spec fn settled(a: &Self, b: &Self) -> bool {
        &&& b.conns() == a.conns()
        &&& forall|i: int| 0 <= i < a.conns() ==> #[trigger] b.mode(i) == a.mode(i)
        &&& forall|i: int| 0 <= i < a.conns() ==> #[trigger] b.limit(i) == a.limit(i)
        &&& b.log() == a.log()
        &&& b.toll() == a.toll()
        &&& b.tables() == a.tables()
        &&& b.maybe() == a.maybe()
        &&& b.torn() == a.torn()
        &&& b.db().faulty() == a.db().faulty()
        &&& b.db().made() == a.db().made()
        &&& b.late() == a.late() || b.late() == 0 && !b.dead()
    }

    /// `false`: all that has committed is on the drive.
    pub fn is_late(&mut self) -> (r: bool)
        requires
            old(self).sound(),
        ensures
            final(self).sound(),
            Self::settled(old(self), final(self)),
            final(self).db() == old(self).db(),
            !r ==> !final(self).dead() && final(self).late() == 0,
    {
        if self.db.is_dead() {
            return true;
        }
        if self.db.count_waiting() > 0 {
            return true;
        }
        self.late = Ghost(0);
        proof {
            self.lemma_settled(old(self));
        }
        false
    }

    /// The first half of `sync`, for when others should go on while the drive works: takes the device out, to be flushed (`Loan::flush`) and given to `land`. Until then
    /// the database is `sound` but not `inv`. `None`: nothing waits for the drive, and nothing changed.
    pub fn lend(&mut self) -> (r: Option<Loan<D>>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).sound(),
            !final(self).dead(),
            Self::settled(old(self), final(self)),
            final(self).late() == old(self).late(),
            final(self).db().hist() == old(self).db().hist(),
            final(self).lent() == r,
            r matches Some(l) ==> l.inv(),
    {
        let r = self.db.lend();
        proof {
            self.lemma_landed(old(self));
            self.lemma_settled(old(self));
        }
        r
    }

    /// The device is back, and `r` is how the flush went.
    pub fn land(&mut self, l: Loan<D>, r: Result<(), DbError>, from: Ghost<Loan<D>>)
        requires
            old(self).sound(),
            old(self).lent() == Some(from@),
            from@.flushed(&l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            !old(self).dead(),
            final(self).inv(),
            Self::settled(old(self), final(self)),
            Self::crash_safe(old(self), final(self)),
            r is Ok ==> !final(self).dead() && final(self).late() == 0,
            r is Err ==> final(self).dead() && final(self).db().faulty(),
    {
        let ok = r.is_ok();
        self.db.land(l, r, from);
        proof {
            self.lemma_landed(old(self));
        }
        if ok {
            self.late = Ghost(0);
        }
        proof {
            self.lemma_settled(old(self));
        }
    }

    /// The open transactions do not notice.
    proof fn lemma_landed(&self, a: &Self)
        requires
            self.conns == a.conns,
            forall|t: nat| #[trigger] born(a.db.history(), t) ==> self.db.snapshot(t) == a.db.snapshot(t),
            self.db.history() == a.db.history() || self.db.history() == a.db.history().push(Event::Sync),
        ensures
            forall|u: nat| #[trigger]
                a.db.active(u) ==> self.db.active(u) && calls(self.db.history(), u) == calls(a.db.history(), u) && self.db.snapshot(u)
                    == a.db.snapshot(u),
    {
        assert forall|u: nat| #[trigger] a.db.active(u) implies self.db.active(u) && calls(self.db.history(), u) == calls(
            a.db.history(),
            u,
        ) && self.db.snapshot(u) == a.db.snapshot(u) by {
            assert(born(a.db.history(), u));
            lemma_push(a.db.history(), Event::Sync, u);
        }
    }

    proof fn lemma_settled(&self, a: &Self)
        requires
            a.sound(),
            !a.db.dead(),
            self.conns == a.conns,
            self.log == a.log,
            self.toll == a.toll,
            self.maybe == a.maybe,
            self.torn == a.torn,
            self.late@ == a.late@ || self.late@ == 0 && !self.db.dead(),
            self.db.inv(),
            self.db.state() == a.db.state(),
            self.db.faulty() == a.db.faulty(),
            self.db.made() == a.db.made(),
            !self.db.dead() && self.late@ == 0 ==> self.db.waiting() == 0,
            forall|s: KvMap| #[trigger] self.db.leaves(s) ==> a.db.leaves(s),
            forall|u: nat| #[trigger]
                a.db.active(u) ==> self.db.active(u) && calls(self.db.history(), u) == calls(a.db.history(), u) && self.db.snapshot(u)
                    == a.db.snapshot(u),
        ensures
            self.sound(),
            Self::settled(a, self),
    {
        assert forall|i: int| 0 <= i < self.conns@.len() implies conn_ok(&self.db, self.log@, #[trigger] self.conns@[i]) && self.mode(i) == a.mode(i) by {
            assert(conn_ok(&a.db, a.log@, a.conns@[i]));
            if let State::Open(t) = self.conns@[i].state {
                assert(a.db.active(t as nat));
                assert(self.db.seen(t as nat) == a.db.seen(t as nat));
            }
        }
        if !self.db.dead() && self.late@ == 0 {
            lemma_synced(&self.db);
        }
        assert forall|s: KvMap| #[trigger] self.db.leaves(s) implies self.left(s) by {
            assert(a.left(s));
        }
        self.db.lemma_leaves();
    }

    /// One step of a scrub (`Database::check`). `None`: the device failed before.
    pub fn check(&self, from: u64, n: u64) -> (r: Option<Scrub>)
        requires
            self.inv(),
        ensures
            r is None == self.dead(),
            r matches Some(s) ==> self.db().scrubbed(from, s) && (s.bad@.len() > 0 ==> self.db().faulty()),
    {
        if self.db.is_dead() {
            return None;
        }
        Some(self.db.check(from, n))
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn set_cache(&self, pages: usize) {
        self.db.keep(pages)
    }

    /// Sets how much a transaction on connection `c` may keep (`kept`), from now on. `false`, and nothing changed: there is no such
    /// connection, or its open transaction keeps more already, or was over the limit and would be under it now. With 0, a transaction
    /// keeps nothing and can only read.
    pub fn set_limit(&mut self, c: usize, bytes: usize) -> (r: bool)
        requires
            old(self).sound(),
        ensures
            final(self).sound(),
            Self::calm(old(self), final(self)),
            r == (c < old(self).conns() && match old(self).mode(c as int) {
                Mode::Open { script, .. } => if weight(script) <= old(self).limit(c as int) {
                    weight(script) <= bytes
                } else {
                    bytes <= old(self).limit(c as int)
                },
                _ => true,
            }),
            !r ==> *final(self) == *old(self),
            r ==> final(self).limit(c as int) == bytes,
            final(self).conns() == old(self).conns(),
            forall|i: int| 0 <= i < old(self).conns() ==> #[trigger] final(self).mode(i) == old(self).mode(i),
            forall|i: int| 0 <= i < old(self).conns() && i != c ==> #[trigger] final(self).limit(i) == old(self).limit(i),
            final(self).toll() == old(self).toll(),
            final(self).db() == old(self).db(),
            final(self).log() == old(self).log(),
    {
        if c >= self.conns.len() {
            return false;
        }
        proof {
            assert(conn_ok(&self.db, self.log@, self.conns@[c as int]));
            assert(rests(self.conns@[c as int]));
        }
        let x = &self.conns[c];
        let used = match x.state {
            State::Open(_) => match x.said {
                Some(_) => x.limit - x.room,
                None => if bytes <= x.limit {
                    0
                } else {
                    return false;
                },
            },
            _ => 0,
        };
        if used > bytes {
            return false;
        }
        let mut z = idle(State::Idle, 0);
        self.conns.set_and_swap(c, &mut z);
        z.limit = bytes;
        z.room = bytes - used;
        self.conns.set_and_swap(c, &mut z);
        proof {
            assert forall|i: int| 0 <= i < self.conns@.len() implies conn_ok(&self.db, self.log@, #[trigger] self.conns@[i]) by {
                assert(conn_ok(&old(self).db, old(self).log@, old(self).conns@[i]));
            }
            assert forall|i: int, j: int| 0 <= i < j < self.conns@.len() implies apart(
                #[trigger] self.conns@[i],
                #[trigger] self.conns@[j],
            ) by {
                assert(apart(old(self).conns@[i], old(self).conns@[j]));
            }
        }
        true
    }

    /// One more connection, outside a transaction; the number `run` knows it by.
    pub fn connect(&mut self) -> (c: usize)
        requires
            old(self).sound(),
        ensures
            final(self).sound(),
            Self::calm(old(self), final(self)),
            c == old(self).conns(),
            final(self).conns() == c + 1,
            final(self).mode(c as int) is Idle,
            final(self).limit(c as int) == LIMIT,
            forall|i: int| 0 <= i < c ==> #[trigger] final(self).mode(i) == old(self).mode(i),
            forall|i: int| 0 <= i < c ==> #[trigger] final(self).limit(i) == old(self).limit(i),
            final(self).toll() == old(self).toll(),
            final(self).db() == old(self).db(),
            final(self).log() == old(self).log(),
    {
        let c = self.conns.len();
        self.conns.push(idle(State::Idle, LIMIT));
        proof {
            assert forall|i: int| 0 <= i < self.conns@.len() implies conn_ok(&self.db, self.log@, #[trigger] self.conns@[i]) by {
                if i < c {
                    assert(conn_ok(&old(self).db, old(self).log@, old(self).conns@[i]));
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < self.conns@.len() implies apart(
                #[trigger] self.conns@[i],
                #[trigger] self.conns@[j],
            ) by {
                if j < c {
                    assert(apart(old(self).conns@[i], old(self).conns@[j]));
                }
            }
        }
        c
    }

    /// How often a commit flushes: what the database was created with.
    pub fn flushes(&self) -> (k: Flushes)
        ensures
            k == flushes(&self.db()),
    {
        crate::db::flushes_exec(&self.db)
    }

    /// A new database without tables, on a device nobody looks at yet, `log` blocks of which are the log.
    pub fn create(dev: D, log: u64) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(s) ==> s.inv() && !s.dead() && s.conns() == 0 && s.late() == 0 && s.tables() == SDb::empty() && s.log() == (Log {
                first: SDb::empty(),
                done: Seq::empty(),
                others: Seq::empty(),
            }) && steps(dev@, device(&s.db()), any()) && s.db().store().kv().log_blocks() == log - 1 && flushes(&s.db()) is Two,
    {
        Self::create_as(dev, log, Flushes::Two)
    }

    /// `create`, of a database whose commits flush as often as `k` says (`db::create_as`).
    pub fn create_as(dev: D, log: u64, k: Flushes) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(s) ==> s.inv() && !s.dead() && s.conns() == 0 && s.late() == 0 && s.tables() == SDb::empty() && s.log() == (Log {
                first: SDb::empty(),
                done: Seq::empty(),
                others: Seq::empty(),
            }) && steps(dev@, device(&s.db()), any()) && s.db().store().kv().log_blocks() == log - 1 && flushes(&s.db()) == k,
    {
        let db = create_as(dev, log, Content::Tables, k)?;
        proof {
            lemma_rel_empty();
        }
        Ok(Self::over(db))
    }

    /// Opens the database that a crash, or an orderly end, left on the device. What it requires the caller
    /// vouches for: `Sql::create` made the file, and only this program changed it since (`theorem`). So its time does not grow with the file
    /// (`db::open_known`); each page is checked when it is read, and one that rotted or was lost gives `Read` or `Corrupt` then.
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            reopens(dev@.media, |s: KvMap| is_rel(s)),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.conns() == 0
                &&& d.late() == 0
                &&& d.log() == (Log { first: d.tables(), done: Seq::empty(), others: Seq::empty() })
                &&& exists|s: KvMap| #[trigger] recovers_to(dev@.media).contains(Some(s)) && d.tables() == rel(s)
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
        let ghost m = dev@.media;
        proof {
            lemma_reopened(m, |s: KvMap| is_rel(s));
        }
        match open_known(dev) {
            Ok(db) => {
                assert(recovers_to(m).contains(Some(db.init())));
                Ok(Self::over(db))
            },
            Err(e) => Err(e),
        }
    }

    /// `open` that first reads every page in use, writes it anew, and refuses the file if one is damaged (`db::open`). That the
    /// pages are tables it cannot check: it requires what `open` does.
    pub fn open_checked(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            reopens(dev@.media, |s: KvMap| is_rel(s)),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.conns() == 0
                &&& d.late() == 0
                &&& d.log() == (Log { first: d.tables(), done: Seq::empty(), others: Seq::empty() })
                &&& exists|s: KvMap| #[trigger] recovers_to(dev@.media).contains(Some(s)) && d.tables() == rel(s)
                &&& steps(dev@, device(&d.db()), any())
                &&& db_disk::disk::calls(dev@, device(&d.db())) <= checked_calls(flushes(&d.db()), d.db().store().kv().room().log as int, dev@.blocks() as int)
                &&& harmless(dev@, device(&d.db()))
                &&& kind_found(dev@, true, flushes(&d.db()), since(&d.db()))
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& fair(e.why, dev@)
                &&& gave_up_checked(dev@, e.dev@)
                &&& harmless(dev@, e.dev@)
                &&& kind_kept(dev@, e.dev@)
                &&& dev@.faulty || dev@.blocks() > usize::MAX
            },
    {
        let ghost m = dev@.media;
        proof {
            lemma_reopened(m, |s: KvMap| is_rel(s));
        }
        match open(dev) {
            Ok(db) => {
                assert(recovers_to(m).contains(Some(db.init())));
                Ok(Self::over(db))
            },
            Err(e) => Err(e),
        }
    }

    /// The SQL database on one that was just opened.
    fn over(db: Db<D>) -> (r: Self)
        requires
            db.inv(),
            !db.dead(),
            db.lent() is None,
            db.waiting() == 0,
            is_rel(db.state()),
        ensures
            r.inv(),
            r.db() == db,
            r.conns() == 0,
            r.late() == 0,
            r.log() == (Log { first: rel(db.state()), done: Seq::empty(), others: Seq::empty() }),
    {
        proof {
            db.lemma_leaves();
            lemma_synced(&db);
        }
        Sql {
            db,
            conns: Vec::new(),
            log: Ghost(Log { first: rel(db.state()), done: Seq::empty(), others: Seq::empty() }),
            maybe: Ghost(None),
            toll: Ghost(Toll { runs: 0, reads: 0, writes: 0, cmps: 0 }),
            torn: Ghost(None),
            late: Ghost(0),
        }
    }
}

} // verus!

impl core::fmt::Display for Fail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Fail::Sql(e) => write!(f, "the statement: {e:?}"),
            Fail::Limit => write!(f, "the transaction would keep more than its limit; it is rolled back"),
            // nobody knows whether that transaction is in it
            Fail::Store(DbError::Io) => write!(f, "the device failed; open the database again to see what was kept"),
            Fail::Store(DbError::Busy) => write!(f, "the device is out for a flush; run it again"),
            Fail::Store(e) => write!(f, "the store: {e:?}; the transaction is rolled back"),
            Fail::RolledBack => write!(f, "the transaction was rolled back, by an earlier error or since the database was opened again; ROLLBACK ends it"),
            Fail::Closed => write!(f, "the database or the snapshot is closed"),
            Fail::NoConn => write!(f, "no such connection"),
        }
    }
}

impl std::error::Error for Fail {}
