//! A SQL database: connections that run statements, with BEGIN, COMMIT and ROLLBACK, on `db::Db`. `Sql::theorem` is the claim
//! over the whole stack; `Sql::run` says what each statement does. Only `create` and `open` ask for more than `inv()`.
//!
//! * A statement outside a transaction is one by itself, on disk before the call returns.
//! * A statement answered with an error of SQL changes nothing, and an open transaction goes on. When the store fails in a
//!   statement, the transaction is rolled back, and until ROLLBACK or COMMIT every statement of that connection is refused, so
//!   that none runs outside the transaction it was meant for.
//! * Any two transactions that write conflict if they overlap, on whatever tables: one that wrote commits only if no other has
//!   since it began (`Conflict` otherwise). The layer below would let more pass, those whose reads are still right. That the
//!   writes then still make a database is a fact about the executor (which reads what it relies on) that its contract does not
//!   state. A statement that failed and undid itself counts as a write.
//! * `connect` never fails and a connection is never given back: a client that leaves inside a transaction should send ROLLBACK, or
//!   old versions stay in memory. One thread at a time; `shared` and `db-guard` are for keys and values only.
//! * `run` needs `inv()`, which every call keeps: a caller in plain Rust has it unless a device panicked inside a call and the panic was
//!   caught. Then the `Sql` must not be used again.
//! * The log has the transactions of BEGIN and COMMIT and the statements that ran alone; what a statement answered is also in `run`'s own
//!   clause (`answered`). Each `open` begins a new log.
#[cfg(verus_only)]
use crate::db::*;
use crate::db::{create, open, Db};
#[cfg(verus_only)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::script::*;
#[allow(unused_imports)]
use crate::text::*;
#[cfg(verus_only)]
use crate::sql::*;
use crate::stmt::*;
use db_disk::disk::Disk;
#[cfg(verus_only)]
use db_disk::disk::{steps, Media};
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
use db_txn::db::{born, frame};
#[allow(unused_imports)]
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::serial::lemma_push;
#[cfg(verus_only)]
use dbpager::vol::cramped;
use dbpager::kv::*;
use dbpager::vol::NotOpened;
#[allow(unused_imports)]
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// Why a statement has no answer.
pub enum Fail {
    /// The statement's own error, as `sem` says.
    Sql(SqlErr),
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
    maybe: Ghost<Option<Script>>,
    #[allow(dead_code)]
    torn: Ghost<Option<SDb>>,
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
    }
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

    /// The transaction whose commit was in doubt when the store died.
    pub closed spec fn maybe(&self) -> Option<Script> {
        self.maybe@
    }

    /// The device failed while it made the last transaction of the log durable, which its client was told as `Io`: these are
    /// the tables without it.
    pub closed spec fn torn(&self) -> Option<SDb> {
        self.torn@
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
    /// that is the one in doubt.
    pub open spec fn left(&self, s: KvMap) -> bool {
        is_rel(s) && {
            ||| rel(s) == self.tables()
            ||| self.maybe() matches Some(x) && run(self.tables(), x) == Some(rel(s))
            ||| self.torn() == Some(rel(s))
        }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.db.inv()
        &&& is_rel(self.db.state())
        &&& accounts(self.log@, rel(self.db.state()))
        &&& forall|i: int| 0 <= i < self.conns@.len() ==> conn_ok(&self.db, self.log@, #[trigger] self.conns@[i])
        &&& forall|i: int, j: int| 0 <= i < j < self.conns@.len() ==> apart(#[trigger] self.conns@[i], #[trigger] self.conns@[j])
        &&& self.maybe@ is Some ==> self.db.dead()
        &&& self.torn@ matches Some(d) ==> self.db.dead() && self.maybe@ is None && without_last(self.log@, d)
        &&& !self.db.dead() ==> self.db.waiting() == 0
        &&& forall|r: Option<KvMap>| #[trigger] self.db.hist().last().contains(r) ==> r is Some && self.left(r->0)
    }

    /// The claim, between any two calls: the transactions, one at a time in the order of their commits, explain every answer
    /// that was given and lead to the committed tables; and if the machine stops now, what it finds afterwards can be
    /// opened and is those tables, or, after a commit failed with `Io`, those with that transaction or the ones without it.
    pub proof fn theorem(&self)
        requires
            self.inv(),
        ensures
            accounts(self.log(), self.tables()),
            self.maybe() is Some ==> self.dead(),
            self.torn() matches Some(d) ==> self.dead() && self.maybe() is None && without_last(self.log(), d),
            past(&self.db()).len() > 0,
            forall|n: Media| #[trigger] past(&self.db()).last().crashes_to(n) ==> reopens(n, |s: KvMap| self.left(s)),
    {
        self.db.theorem();
        lemma_past(&self.db);
        let m = device(&self.db).trace.last();
        assert(self.db.hist().last() == recovers_to(m));
        assert forall|n: Media| #[trigger] m.crashes_to(n) implies reopens(n, |s: KvMap| self.left(s)) by {
            lemma_reopens(m, n, |s: KvMap| self.left(s));
        }
    }

    // ---- what a call does ----

    /// The other connections, and what the log said before.
    pub open spec fn rest_kept(a: &Self, b: &Self, c: int) -> bool {
        &&& b.conns() == a.conns()
        &&& forall|i: int| 0 <= i < a.conns() && i != c ==> #[trigger] b.mode(i) == a.mode(i)
        &&& grows(a.log(), b.log())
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
            a.inv(),
            b.inv(),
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

    /// Nothing a crash could see.
    spec fn quiet(a: &Self, b: &Self) -> bool {
        &&& b.db.state() == a.db.state()
        &&& b.db.hist() == a.db.hist()
        &&& b.db.dead() == a.db.dead()
        &&& b.db.waiting() == a.db.waiting()
        &&& b.maybe == a.maybe
        &&& b.torn == a.torn
    }

    /// The connections after a call on `c`.
    proof fn lemma_conns(a: &Self, b: &Self, c: int)
        requires
            a.inv(),
            0 <= c < a.conns@.len(),
            b.conns@.len() == a.conns@.len(),
            forall|i: int| 0 <= i < a.conns@.len() && i != c ==> #[trigger] b.conns@[i] == a.conns@[i],
            conn_ok(&b.db, b.log@, b.conns@[c]),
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

    proof fn lemma_not_started(a: &Self, b: &Self, c: int)
        requires
            a.inv(),
            b.db.inv(),
            Self::quiet(a, b),
            frame(&a.db, &b.db),
            b.db.history() == a.db.history(),
            0 <= c < a.conns@.len(),
            a.conns@[c].state is Idle,
            b.conns == a.conns,
            b.log == a.log,
        ensures
            b.inv(),
            Self::rest_kept(a, b, c),
            b.mode(c) is Idle,
    {
        Self::lemma_flush(a, b);
        Self::lemma_conns(a, b, c);
    }

    proof fn lemma_started(a: &Self, b: &Self, c: int, t: u64)
        requires
            a.inv(),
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
                Conn { state: State::Open(t), script: Ghost(Seq::empty()), at: Ghost(a.log@.done.len()) },
            ),
            b.log == a.log,
        ensures
            b.inv(),
            Self::rest_kept(a, b, c),
            b.mode(c) == (Mode::Open { at: a.log@.done.len(), script: Seq::empty(), sees: a.tables() }),
    {
        lemma_new_conn(&b.db, b.log@, b.conns@[c]);
        Self::lemma_event(a, b, t as nat, Event::Begin { t: t as nat });
        Self::lemma_conns(a, b, c);
    }

    /// Begins a transaction on connection `c`.
    fn start(&mut self, c: usize) -> (r: Result<u64, DbError>)
        requires
            old(self).inv(),
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Idle,
        ensures
            final(self).inv(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).log == old(self).log,
            r matches Ok(t) ==> final(self).conns@[c as int].state == State::Open(t) && final(self).mode(c as int) == (Mode::Open {
                at: old(self).log@.done.len(),
                script: Seq::empty(),
                sees: old(self).tables(),
            }) && final(self).db.snapshot(t as nat) == final(self).db.state(),
            r matches Err(e) ==> e is Full && final(self).mode(c as int) is Idle,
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
                self.conns.set(
                    c,
                    Conn { state: State::Open(t), script: Ghost(Seq::empty()), at: Ghost(self.log@.done.len()) },
                );
                proof {
                    Self::lemma_started(old(self), self, c as int, t);
                }
                Ok(t)
            },
        }
    }

    /// Takes connection `c` out of the transaction `t`, which has just ended without a change, and records what it said.
    fn close(&mut self, c: usize, t: u64, state: State, Ghost(a): Ghost<Self>)
        requires
            a.inv(),
            c < a.conns@.len(),
            a.conns@[c as int].state == State::Open(t),
            old(self).conns == a.conns,
            old(self).log == a.log,
            old(self).maybe@ is Some ==> old(self).db.dead(),
            old(self).torn@ matches Some(d) ==> old(self).db.dead() && old(self).maybe@ is None && without_last(a.log@, d),
            old(self).db.inv(),
            old(self).db.state() == a.db.state(),
            !old(self).db.dead() ==> old(self).db.waiting() == 0,
            forall|r: Option<KvMap>| #[trigger] old(self).db.hist().last().contains(r) ==> r is Some && old(self).left(r->0),
            forall|u: nat| #[trigger]
                a.db.active(u) && u != t ==> old(self).db.active(u) && calls(old(self).db.history(), u) == calls(
                    a.db.history(),
                    u,
                ) && old(self).db.snapshot(u) == a.db.snapshot(u),
            !(state is Open),
        ensures
            final(self).inv(),
            Self::rest_kept(&a, final(self), c as int),
            final(self).db == old(self).db,
            final(self).maybe == old(self).maybe,
            final(self).torn == old(self).torn,
            final(self).conns@[c as int].state == state,
            final(self).log@ == (Log { others: a.log@.others.push((a.conns@[c as int].at@, a.conns@[c as int].script@)), ..a.log@ }),
    {
        let ghost x = self.conns@[c as int];
        self.log = Ghost(Log { others: self.log@.others.push((x.at@, x.script@)), ..self.log@ });
        self.conns.set(c, Conn { state, script: Ghost(Seq::empty()), at: Ghost(0) });
        proof {
            assert(conn_ok(&a.db, a.log@, a.conns@[c as int]));
            lemma_other(a.log@, rel(a.db.state()), x.at@, x.script@);
            Self::lemma_conns(&a, self, c as int);
        }
    }

    /// Rolls `t` back.
    fn give_up(&mut self, c: usize, t: u64, state: State)
        requires
            old(self).inv(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            !(state is Open),
        ensures
            final(self).inv(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).conns@[c as int].state == state,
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

    /// Runs a statement in `t`.
    fn step(&mut self, c: usize, t: u64, q: &Option<Stmt>, params: &Vec<Value>, goes_on: bool, Ghost(sql): Ghost<Seq<u8>>) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
            reads_as(sql, *q),
        ensures
            final(self).inv(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).log@.done == old(self).log@.done,
            ({
                let d = rel(old(self).db.seen(t as nat));
                let want = means(sql, vals(params@), d);
                let x = old(self).conns@[c as int];
                let y = final(self).conns@[c as int];
                match r {
                    Ok(o) => {
                        &&& want matches Ok(w) && w.1 == o@ && rel(final(self).db.seen(t as nat)) == w.0
                        &&& y.state == State::Open(t) && y.at == x.at
                        &&& y.script@ == x.script@.push(Said { sql, params: vals(params@), out: Ok(o@) })
                        &&& final(self).db.snapshot(t as nat) == old(self).db.snapshot(t as nat)
                        &&& final(self).log == old(self).log
                    },
                    Err(Fail::Sql(e)) => {
                        &&& want == Err::<(SDb, SOut), SqlErr>(e)
                        &&& rel(final(self).db.seen(t as nat)) == d
                        &&& y.state == State::Open(t) && y.at == x.at
                        &&& y.script@ == x.script@.push(Said { sql, params: vals(params@), out: Err(e) })
                        &&& final(self).db.snapshot(t as nat) == old(self).db.snapshot(t as nat)
                        &&& final(self).log == old(self).log
                    },
                    Err(Fail::Store(_)) => y.state is Failed,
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
        let r = statement(&mut self.db, t, q, params, goes_on, Ghost(sql));
        proof {
            assert forall|u: nat| #[trigger] a.db.active(u) && u != t implies self.db.active(u) && calls(self.db.history(), u)
                == calls(a.db.history(), u) && self.db.snapshot(u) == a.db.snapshot(u) by {
                lemma_rest_same(&a.db, &self.db, t as nat, u);
            }
            lemma_rest_same(&a.db, &self.db, t as nat, t as nat);
        }
        let ghost s0 = rel(a.db.snapshot(t as nat));
        match r {
            Ok(o) => {
                let ghost s1 = x.script@.push(Said { sql, params: vals(params@), out: Ok(o@) });
                self.conns.set(c, Conn { state: State::Open(t), script: Ghost(s1), at: Ghost(x.at@) });
                proof {
                    lemma_run_say(s0, x.script@, d, sql, vals(params@), Ok(o@), rel(self.db.seen(t as nat)));
                    Self::lemma_conns(&a, self, c as int);
                }
                Ok(o)
            },
            Err(DbErr::Sql(e)) => {
                let ghost s1 = x.script@.push(Said { sql, params: vals(params@), out: Err(e) });
                self.conns.set(c, Conn { state: State::Open(t), script: Ghost(s1), at: Ghost(x.at@) });
                proof {
                    lemma_run_say(s0, x.script@, d, sql, vals(params@), Err(e), d);
                    Self::lemma_conns(&a, self, c as int);
                }
                Err(Fail::Sql(e))
            },
            Err(DbErr::Store(e)) => {
                let ghost b = *self;
                self.db.abort(t);
                proof {
                    Self::lemma_event(&b, self, t as nat, Event::Abort { t: t as nat });
                }
                self.close(c, t, State::Failed, Ghost(a));
                Err(Fail::Store(e))
            },
        }
    }

    /// Commits `t`, on disk when this returns `Ok`.
    fn commit(&mut self, c: usize, t: u64) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state == State::Open(t),
        ensures
            final(self).inv(),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            final(self).conns@[c as int].state is Idle,
            ({
                let (a, b) = (*old(self), *final(self));
                let x = a.conns@[c as int];
                let sees = rel(a.db.seen(t as nat));
                let wrote = b.tables() == sees && b.log@ == (Log { done: a.log@.done.push(x.script@), ..a.log@ });
                let not = b.tables() == a.tables() && b.log@ == (Log { others: a.log@.others.push((x.at@, x.script@)), ..a.log@ });
                match r {
                    Ok(_) => !b.db.dead() && (wrote || not && sees == rel(a.db.snapshot(t as nat))),
                    Err(e) => (not || b.db.dead() && wrote) && (e is Io ==> a.db.faulty()),
                }
            }),
    {
        let ghost a = *self;
        let ghost x = self.conns@[c as int];
        proof {
            assert(conn_ok(&self.db, self.log@, x));
            self.db.lemma_leaves();
            lemma_synced(&self.db);
        }
        let reader = self.db.is_reader(t);
        if !reader && !self.db.is_newest(t) {
            self.give_up(c, t, State::Idle);
            return Err(DbError::Conflict);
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
                if let DbError::Io = e {
                    self.maybe = Ghost(Some(x.script@));
                    assert(run(self.tables(), x.script@) == Some(rel(seen)));
                } else {
                    proof {
                        lemma_synced(&self.db);
                    }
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
                Err(e)
            },
            Ok(()) => {
                let ghost b = *self;
                let r = self.db.sync();
                proof {
                    assert forall|k: int, r: Option<KvMap>|
                        a.db.hist().len() <= k < self.db.hist().len() && #[trigger] self.db.hist()[k].contains(r) implies r is Some && (
                    r->0 == a.db.state() || r->0 == seen) by {
                        if k < b.db.hist().len() {
                            assert(b.db.hist()[k].contains(r));
                            assert(a.db.leaves(r->0) || r->0 == seen);
                        } else {
                            assert(b.db.leaves(r->0));
                        }
                    }
                    self.db.lemma_leaves();
                    if r is Ok {
                        lemma_synced(&self.db);
                    } else {
                        self.torn@ = Some(rel(a.db.state()));
                    }
                    Self::lemma_flush(&b, self);
                    lemma_done(a.log@, rel(a.db.state()), x.script@, rel(seen));
                }
                self.log = Ghost(Log { done: self.log@.done.push(x.script@), ..self.log@ });
                self.conns.set(c, Conn { state: State::Idle, script: Ghost(Seq::empty()), at: Ghost(0) });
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

    /// A statement outside a transaction: one by itself.
    fn alone(&mut self, c: usize, q: &Option<Stmt>, params: &Vec<Value>, Ghost(sql): Ghost<Seq<u8>>) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
            !old(self).db.dead(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Idle,
            reads_as(sql, *q),
            !(word(sql) is Begin),
        ensures
            final(self).inv(),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            Self::answered(old(self), final(self), c as int, sql, vals(params@), r),
    {
        let t = match self.start(c) {
            Ok(t) => t,
            Err(e) => return Err(Fail::Store(e)),
        };
        let r = self.step(c, t, q, params, false, Ghost(sql));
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
                match self.commit(c, t) {
                    Ok(()) => Ok(o),
                    Err(e) => Err(Fail::Store(e)),
                }
            },
        }
    }

    /// The transaction of connection `c` is gone, and its client knows.
    fn reset(&mut self, c: usize)
        requires
            old(self).inv(),
            c < old(self).conns@.len(),
            old(self).conns@[c as int].state is Failed,
        ensures
            final(self).inv(),
            Self::quiet(old(self), final(self)),
            Self::rest_kept(old(self), final(self), c as int),
            final(self).log == old(self).log,
            final(self).conns@[c as int].state is Idle,
    {
        self.conns.set(c, Conn { state: State::Idle, script: Ghost(Seq::empty()), at: Ghost(0) });
        proof {
            Self::lemma_conns(old(self), self, c as int);
        }
    }

    // ---- the calls ----

    /// What the answer `r` to `sql` on connection `c` says, in a call from `a` to `b`.
    pub open spec fn answered(a: &Self, b: &Self, c: int, sql: Seq<u8>, params: Seq<SVal>, r: Result<Out, Fail>) -> bool {
        let said = |out: Res<SOut>| Said { sql, params, out };
        match a.mode(c) {
            Mode::Idle => if word(sql) is Begin {
                &&& b.tables() == a.tables()
                &&& match r {
                    Ok(o) => o is Done && b.mode(c) == (Mode::Open { at: a.log().done.len(), script: Seq::empty(), sees: a.tables() }),
                    // 2^64 transactions were opened
                    Err(e) => e == Fail::Store(DbError::Full) && b.mode(c) is Idle,
                }
            } else {
                &&& b.mode(c) is Idle
                &&& match r {
                    Ok(o) => means(sql, params, a.tables()) == Ok::<(SDb, SOut), SqlErr>((b.tables(), o@)),
                    Err(Fail::Sql(e)) => means(sql, params, a.tables()) == Err::<(SDb, SOut), SqlErr>(e) && b.tables()
                        == a.tables(),
                    // `Io` after the commit went through: the tables have it, and nothing more can be done until a reopen
                    Err(Fail::Store(_)) => b.tables() == a.tables() || b.dead() && (means(sql, params, a.tables()) matches Ok(w)
                        && b.tables() == w.0),
                    Err(_) => false,
                }
            },
            Mode::Open { at, script, sees } => if word(sql) is Commit {
                let wrote = b.tables() == sees && b.log() == (Log { done: a.log().done.push(script), ..a.log() });
                let not = b.tables() == a.tables() && b.log() == (Log { others: a.log().others.push((at, script)), ..a.log() });
                &&& b.mode(c) is Idle
                &&& match r {
                    // it wrote, or only read
                    Ok(o) => o is Done && !b.dead() && (wrote || not && run_all(a.log().first, a.log().done.take(at as int)) == Some(
                        sees,
                    )),
                    Err(e) => (e matches Fail::Store(x) && (x is Io ==> a.db().faulty())) && (not || b.dead() && wrote),
                }
            } else if word(sql) is Rollback {
                b.tables() == a.tables() && b.mode(c) is Idle && (r matches Ok(o) && o is Done)
            } else {
                &&& b.tables() == a.tables()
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
                    Err(e) => e is Store && b.mode(c) is Failed,
                }
            },
            Mode::Failed => {
                &&& b.tables() == a.tables()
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

    /// Runs the text of one statement on connection `c`; `params` are the values of `?1`, `?2` and so on.
    pub fn run(&mut self, c: usize, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, Fail>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            Self::rest_kept(old(self), final(self), c as int),
            Self::crash_safe(old(self), final(self)),
            if c >= old(self).conns() {
                r == Err::<Out, Fail>(Fail::NoConn) && *final(self) == *old(self)
            } else if old(self).dead() {
                r == Err::<Out, Fail>(Fail::Closed) && *final(self) == *old(self)
            } else {
                Self::answered(old(self), final(self), c as int, sql@, vals(params@), r)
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
                Kind::Begin => match self.start(c) {
                    Ok(_) => Ok(Out::Done),
                    Err(e) => Err(Fail::Store(e)),
                },
                _ => self.alone(c, &q, params, Ghost(sql@)),
            },
            State::Open(t) => match k {
                Kind::Commit => match self.commit(c, t) {
                    Ok(()) => Ok(Out::Done),
                    Err(e) => Err(Fail::Store(e)),
                },
                Kind::Rollback => {
                    self.give_up(c, t, State::Idle);
                    Ok(Out::Done)
                },
                _ => self.step(c, t, &q, params, true, Ghost(sql@)),
            },
        }
    }

    /// What `run` needs of the invariant.
    proof fn lemma_inv(&self, c: int)
        requires
            self.inv(),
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

    /// One more connection, outside a transaction; the number `run` knows it by.
    pub fn connect(&mut self) -> (c: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            c == old(self).conns(),
            final(self).conns() == c + 1,
            final(self).mode(c as int) is Idle,
            forall|i: int| 0 <= i < c ==> #[trigger] final(self).mode(i) == old(self).mode(i),
            final(self).db() == old(self).db(),
            final(self).log() == old(self).log(),
            final(self).maybe() == old(self).maybe(),
            final(self).torn() == old(self).torn(),
    {
        let c = self.conns.len();
        self.conns.push(Conn { state: State::Idle, script: Ghost(Seq::empty()), at: Ghost(0) });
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

    /// A new database without tables, on a device nobody looks at yet, `log` blocks of which are the log.
    pub fn create(dev: D, log: u64) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(s) ==> s.inv() && !s.dead() && s.conns() == 0 && s.tables() == SDb::empty() && s.log() == (Log {
                first: SDb::empty(),
                done: Seq::empty(),
                others: Seq::empty(),
            }) && steps(dev@, device(&s.db()), any()),
    {
        let db = create(dev, log)?;
        proof {
            lemma_rel_empty();
        }
        Ok(Self::over(db))
    }

    /// Opens the database that a crash, or an orderly end, left on the device. What it requires follows from `theorem`; the
    /// key-value layer under it checks every page all the same (`db::open`).
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            reopens(dev@.media, |s: KvMap| is_rel(s)),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.conns() == 0
                &&& d.log() == (Log { first: d.tables(), done: Seq::empty(), others: Seq::empty() })
                &&& exists|s: KvMap| #[trigger] recovers_to(dev@.media).contains(Some(s)) && d.tables() == rel(s)
                &&& steps(dev@, device(&d.db()), any())
                &&& harmless(dev@, device(&d.db()))
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& harmless(dev@, e.dev@)
                &&& dev@.faulty || cramped(dev@.media.cur) || dev@.blocks() > usize::MAX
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
            db.waiting() == 0,
            is_rel(db.state()),
        ensures
            r.inv(),
            r.db() == db,
            r.conns() == 0,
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
            torn: Ghost(None),
        }
    }
}

} // verus!
