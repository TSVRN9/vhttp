//! `crate::copy` of a SQL database: the snapshot is an open transaction of a connection of its own, so the other connections go on, and
//! what `Sql::run` says of them (`rest_kept`) says that the snapshot stays. The copy is of keys and values, rows and
//! indexes as they are stored; it has the same tables because it is the same map.
use super::*;
use crate::api::{read_error, Error};
use crate::copy::*;
#[cfg(verus_only)]
use db_disk::part::any;

verus! {

/// A connection in a transaction that is only read: the snapshot.
pub struct SqlSnap {
    c: usize,
    /// How often its database flushes.
    k: Flushes,
    #[allow(dead_code)]
    m: Ghost<KvMap>,
}

/// A call from `a` to `b` that no client can tell from none.
pub open spec fn unseen<D: Disk>(a: &Sql<D>, b: &Sql<D>) -> bool {
    &&& b.conns() == a.conns()
    &&& forall|i: int| 0 <= i < a.conns() ==> #[trigger] b.mode(i) == a.mode(i)
    &&& forall|i: int| 0 <= i < a.conns() ==> #[trigger] b.limit(i) == a.limit(i)
    &&& b.log() == a.log()
    &&& b.toll() == a.toll()
    &&& b.maybe() == a.maybe()
    &&& b.torn() == a.torn()
    &&& b.late() == a.late()
    &&& b.db().state() == a.db().state()
    &&& b.db().hist() == a.db().hist()
    &&& b.db().dead() == a.db().dead()
    &&& b.db().faulty() == a.db().faulty()
}

impl SqlSnap {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        is_rel(self.m@)
    }

    pub proof fn lemma_rel(tracked &self)
        ensures
            is_rel(self.snap()),
    {
        use_type_invariant(self);
    }

    pub(super) fn number(&self) -> (c: usize)
        ensures
            c == self.conn(),
    {
        self.c
    }

    /// The connection.
    pub closed spec fn conn(&self) -> int {
        self.c as int
    }

    pub closed spec fn snap(&self) -> KvMap {
        self.m@
    }

    /// How often a commit flushes in the source, and so in the copy.
    pub closed spec fn flushes(&self) -> Flushes {
        self.k
    }

    pub open spec fn tables(&self) -> SDb {
        rel(self.snap())
    }

    /// Its connection of `src` is in the transaction still, and sees these tables. A `run` on any other connection keeps this
    /// (`Sql::rest_kept`).
    pub open spec fn of<D: Disk>(&self, src: &Sql<D>) -> bool {
        &&& 0 <= self.conn() < src.conns()
        &&& src.mode(self.conn()) matches Mode::Open { sees, .. } && sees == self.tables()
    }

    /// Takes the committed tables as they are now, as BEGIN does, on connection `c`, which must be in no transaction and be left alone until `end`.
    pub fn begin<D: Disk>(src: &mut Sql<D>, c: usize) -> (r: Result<Self, Fail>)
        requires
            old(src).sound(),
        ensures
            final(src).sound(),
            Sql::calm(old(src), final(src)),
            Sql::rest_kept(old(src), final(src), c as int),
            final(src).tables() == old(src).tables(),
            final(src).log() == old(src).log(),
            final(src).db().hist() == old(src).db().hist(),
            r matches Ok(s) ==> s.of(final(src)) && s.conn() == c && s.snap() == old(src).db().state() && s.flushes() == flushes(&old(src).db()) && is_rel(s.snap()),
            r is Err ==> unseen(old(src), final(src)),
            r matches Err(e) ==> c < old(src).conns() && old(src).mode(c as int) is Idle ==> e is Closed || e == Fail::Store(DbError::Full),
    {
        if c >= src.conns.len() {
            return Err(Fail::NoConn);
        }
        if src.db.is_dead() {
            return Err(Fail::Closed);
        }
        match src.conns[c].state {
            State::Idle => {},
            State::Open(_) => return Err(Fail::Sql(SqlErr::TxnControl)),
            State::Failed => return Err(Fail::RolledBack),
        }
        let ghost m = src.db.state();
        let k = src.flushes();
        match src.start(c, true) {
            Ok(_) => Ok(SqlSnap { c, k, m: Ghost(m) }),
            Err(e) => Err(Fail::Store(e)),
        }
    }

    /// `Snap::rows`.
    pub fn rows<D: Disk>(&self, src: &mut Sql<D>, from: &[u8], most: usize) -> (r: Result<Chunk, Error>)
        requires
            old(src).inv(),
        ensures
            final(src).inv(),
            unseen(old(src), final(src)),
            self.of(old(src)) ==> self.of(final(src)),
            r matches Ok(c) ==> c.rows@.len() <= if most == 0 { 1 } else { most } && (self.of(old(src)) ==> gives(
                c,
                self.snap(),
                Some(from@),
            )),
            r matches Err(e) ==> {
                ||| e is Closed && old(src).dead()
                ||| e is NoTxn && !self.of(old(src))
                ||| (e is Read || e is Corrupt) && old(src).db().faulty()
            },
    {
        if src.db.is_dead() {
            return Err(Error::Closed);
        }
        if self.c >= src.conns.len() {
            return Err(Error::NoTxn);
        }
        let t = match src.conns[self.c].state {
            State::Open(t) => t,
            _ => return Err(Error::NoTxn),
        };
        let ghost c = self.c as int;
        proof {
            use_type_invariant(self);
            assert(conn_ok(&src.db, src.log@, src.conns@[c]));
            if self.of(old(src)) {
                lemma_same_map(src.db.seen(t as nat), self.m@);
            }
        }
        let r = gather(&mut src.db, t, from, most);
        proof {
            let (a, b) = (*old(src), *src);
            assert(born(a.db.history(), t as nat));
            let es = choose|es: Seq<Event>| #[trigger] reads_of(es, t as nat) && b.db.history() == a.db.history() + es;
            assert forall|u: nat| #[trigger] a.db.active(u) && u != t implies b.db.active(u) && calls(b.db.history(), u) == calls(
                a.db.history(),
                u,
            ) && b.db.snapshot(u) == a.db.snapshot(u) by {
                assert(born(a.db.history(), u));
                lemma_others(a.db.history(), es, u);
            }
            Sql::lemma_conns(&a, &b, c);
            assert(forall|s: KvMap| #[trigger] b.left(s) == a.left(s));
        }
        match r {
            Ok(c) => Ok(c),
            Err(e) => Err(read_error(e)),
        }
    }

    /// `Snap::copier`.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.snap() && c.next() == Some(
                Seq::<u8>::empty(),
            ) && steps(dev@, device(&c.db()), any()) && flushes(&c.db()) == self.flushes(),
    {
        Copier::create(dev, log, self.m, Content::Tables, self.k)
    }

    /// `Snap::step`.
    pub fn step<D: Disk, E: Disk>(&self, src: &mut Sql<D>, to: &mut Copier<E>, most: usize) -> (r: Result<bool, Stop>)
        requires
            old(src).inv(),
        ensures
            final(src).inv(),
            unseen(old(src), final(src)),
            stepped(old(to), final(to), self.snap(), self.of(old(src)), r),
            self.of(old(src)) ==> self.of(final(src)),
            r matches Err(Stop::Source(e)) ==> {
                ||| e is Closed && old(src).dead()
                ||| e is NoTxn && !self.of(old(src))
                ||| (e is Read || e is Corrupt) && old(src).db().faulty()
            },
    {
        if to.is_closed() {
            return Err(Stop::Dest(Error::Closed));
        }
        let r = match to.place() {
            Some(from) => self.rows(src, from, most),
            None => return Ok(true),
        };
        match r {
            Ok(c) => go_on(to, c, self.m),
            Err(e) => Err(Stop::Source(e)),
        }
    }

    /// Gives the connection back.
    pub fn end<D: Disk>(self, src: &mut Sql<D>)
        requires
            old(src).sound(),
        ensures
            final(src).sound(),
            Sql::calm(old(src), final(src)),
            Sql::rest_kept(old(src), final(src), self.conn()),
            final(src).tables() == old(src).tables(),
            final(src).log().done == old(src).log().done,
            final(src).db().hist() == old(src).db().hist(),
            self.of(old(src)) ==> final(src).mode(self.conn()) is Idle,
    {
        if self.c < src.conns.len() {
            if let State::Open(t) = src.conns[self.c].state {
                src.give_up(self.c, t, State::Idle);
            }
        }
    }

    /// The copy as a SQL database, once it is whole: the snapshot's tables, durable. `Sql::open` may open its device whenever, and finds these tables.
    pub fn finish<E: Disk>(&self, to: Copier<E>) -> (r: Result<Sql<E>, Copier<E>>)
        requires
            to.on_track(),
            to.snap() == self.snap(),
        ensures
            r matches Ok(d) ==> {
                &&& d.inv()
                &&& !d.dead()
                &&& d.conns() == 0
                &&& d.tables() == self.tables()
                &&& d.log() == (Log { first: self.tables(), done: Seq::empty(), others: Seq::empty() })
                &&& is_copy(&d.db(), self.snap())
                &&& forall|n: Media| #[trigger] past(&d.db()).last().crashes_to(n) ==> reopens(n, |s: KvMap| is_rel(s)) && reopens(
                    n,
                    |s: KvMap| rel(s) == self.tables(),
                )
            },
            r matches Err(c) ==> c == to && (to.closed() || to.next() is Some),
    {
        let mut d = to.finish()?;
        proof {
            use_type_invariant(self);
        }
        let ghost x = d;
        match d.take() {
            Some(db) => {
                let r = Sql::over(*db);
                proof {
                    let m = self.m@;
                    assert forall|n: Media| #[trigger] past(&r.db()).last().crashes_to(n) implies reopens(n, |s: KvMap| is_rel(s)) && reopens(
                        n,
                        |s: KvMap| rel(s) == self.tables(),
                    ) by {
                        assert(reopens(n, |s: KvMap| s == m));
                    }
                }
                Ok(r)
            },
            None => {
                proof {
                    assert(false);
                }
                vstd::pervasive::unreached()
            },
        }
    }
}

} // verus!
