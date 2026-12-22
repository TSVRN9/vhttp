//! One statement in an open transaction, in the terms of `rel` and `text`: the executor's contract and the grammar stay below.
#[cfg(verus_only)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::text::*;
use crate::sql::*;
#[allow(unused_imports)]
use crate::script::*;
#[allow(unused_imports)]
use db_query::ast::*;
use db_query::change::DbErr;
use db_query::exec::*;
#[cfg(verus_only)]
use db_query::store::ready;
#[cfg(verus_only)]
use db_query::cost::cost;
#[allow(unused_imports)]
use db_query::map::OrderedMap;
use db_query::meter::Meter;
#[cfg(verus_only)]
use db_query::meter::{Cost, Work};
use db_query::parse_stmt::parse;
#[allow(unused_imports)]
use db_query::sem::*;
use db_query::val::*;
use db_txn::db::TxnDb;
use db_txn::store::VersionedStore;
use vstd::prelude::*;

verus! {

/// Which of the three a statement is.
pub enum Kind {
    Begin,
    Commit,
    Rollback,
    Other,
}

/// Parses a text.
pub fn read(sql: &[u8]) -> (r: (Kind, Option<Stmt>))
    ensures
        reads_as(sql@, r.1),
        match r.0 {
            Kind::Begin => word(sql@) is Begin,
            Kind::Commit => word(sql@) is Commit,
            Kind::Rollback => word(sql@) is Rollback,
            Kind::Other => word(sql@) is Other,
        },
{
    let q = parse(sql);
    proof {
        lemma_reads(sql@, q);
    }
    let k = match &q {
        Some(Stmt::Begin) => Kind::Begin,
        Some(Stmt::Commit) => Kind::Commit,
        Some(Stmt::Rollback) => Kind::Rollback,
        _ => Kind::Other,
    };
    (k, q)
}

/// The toll after a run that counted from nothing.
proof fn lemma_toll<E>(a: Toll, z: Work, w: Work, c: Cost, r: Result<Out, DbErr<E>>)
    requires
        paid(z, w, c, r),
        z.reads == 0,
        z.writes == 0,
        z.cmps == 0,
    ensures
        within(a, tolled(a, w), 1, c),
{
}

/// What a run did to the map that the meter had.
proof fn lemma_ran<M: OrderedMap>(a: Meter<M>, b: Meter<M>, db: SDb, want: Res<(SDb, SOut)>, r: Result<Out, DbErr<M::Error>>)
    requires
        ran(a, b, db, want, r),
        a.view() == a.map().view(),
        b.inv() == b.map().inv(),
        b.failed() == b.map().failed(),
        b.view() == b.map().view(),
    ensures
        ran(a.map(), b.map(), db, want, r),
{
    hide(db_query::layout::stores);
}

spec fn tolled(a: Toll, w: Work) -> Toll {
    Toll { runs: a.runs + 1, reads: a.reads + w.reads, writes: a.writes + w.writes, cmps: a.cmps + w.cmps }
}

/// Runs a statement on a map that counts, and adds what it counted to the toll.
fn counted<M: OrderedMap>(m: &mut M, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>, toll: &mut Ghost<Toll>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
        within(old(toll)@, final(toll)@, 1, cost(q@, vals(params@), db)),
{
    hide(db_wf);
    hide(db_query::layout::stores);
    hide(sem);
    hide(cost);
    hide(paid);
    hide(within);
    hide(ran);
    let mut c = Meter::new(m);
    let ghost z = c.work();
    let ghost c0 = c;
    proof {
        c.lemma_map();
    }
    let r = execute_on(&mut c, q, params, Ghost(db));
    proof {
        c.lemma_map();
        lemma_ran(c0, c, db, sem(q@, vals(params@), db), r);
        lemma_toll(toll@, z, c.work(), cost(q@, vals(params@), db), r);
        toll@ = tolled(toll@, c.work());
    }
    c.finish();
    r
}

/// Runs a statement in the open transaction `t`, which holds a SQL database. With `go_on` the transaction goes on after an
/// error of SQL: then the store forgets what the statement wrote, and a transaction that only failed is one that only read.
pub fn statement<S: VersionedStore>(
    db: &mut TxnDb<S>,
    t: u64,
    q: &Option<Stmt>,
    params: &Vec<Value>,
    go_on: bool,
    Ghost(sql): Ghost<Seq<u8>>,
    toll: &mut Ghost<Toll>,
) -> (r: Result<Out, DbErr<dbspec::seams::DbError>>)
    requires
        old(db).inv(),
        !old(db).dead(),
        old(db).lent() is None,
        old(db).active(t as nat),
        is_rel(old(db).seen(t as nat)),
        reads_as(sql, *q),
    ensures
        final(db).inv(),
        !final(db).dead(),
        final(db).lent() is None,
        final(db).active(t as nat),
        rest(final(db), t as nat) == rest(old(db), t as nat),
        within(old(toll)@, final(toll)@, 1, costs(sql, vals(params@), rel(old(db).seen(t as nat)))),
        ({
            let d = rel(old(db).seen(t as nat));
            let e = final(db).seen(t as nat);
            match r {
                Ok(o) => is_rel(e) && means(sql, vals(params@), d) == Ok::<(SDb, SOut), SqlErr>((rel(e), o@)) && (over_long(rel(e))
                    ==> over_long(d)),
                Err(DbErr::Sql(x)) => is_rel(e) && rel(e) == d && (go_on ==> e == old(db).seen(t as nat)) && means(sql, vals(params@), d) == Err::<(SDb, SOut), SqlErr>(x),
                Err(DbErr::Store(e)) => e is TooBig && too_long(sql, vals(params@), d) || (e is Read || e is Corrupt) && old(db).faulty(),
            }
        }),
{
    let ghost d = rel(db.seen(t as nat));
    proof {
        lemma_means(sql, vals(params@), d);
        lemma_is_rel(db.seen(t as nat));
        lemma_text(sql, *q, vals(params@), d);
    }
    let q = match q {
        None => return Err(DbErr::Sql(SqlErr::Syntax)),
        Some(q) => q,
    };
    if go_on {
        db.savepoint(t);
        proof {
            lemma_rest(old(db), db, t as nat);
        }
    }
    let ghost a = *db;
    let mut m = SqlMap::new(db, t);
    proof {
        m.lemma_base();
    }
    let r = counted(&mut m, q, params, Ghost(d), toll);
    proof {
        m.lemma_base();
        assert(m.base().rest == rest(old(db), t as nat));
        assert(m.base().saved == a.saved(t as nat));
        assert(m.base().rest.t == t as nat);
        assert(m.txn() == t as nat);
        match r {
            Ok(_) => lemma_rel(m.view(), sem(q@, vals(params@), d)->Ok_0.0),
            Err(DbErr::Sql(_)) => lemma_rel(m.view(), d),
            Err(DbErr::Store(_)) => {},
        }
    }
    let ghost v = m.view();
    let (why, long) = m.finish();
    if let Some(e) = why {
        return Err(DbErr::Store(e));
    }
    if r.is_ok() {
        proof {
            lemma_over_long(v);
            lemma_over_long(old(db).seen(t as nat));
        }
        // the statement is refused, not the COMMIT after it
        if long {
            return Err(DbErr::Store(dbspec::seams::DbError::TooBig));
        }
    }
    if go_on && matches!(r, Err(DbErr::Sql(_))) {
        let ghost b = *db;
        db.undo(t);
        proof {
            lemma_rest(&b, db, t as nat);
        }
    }
    r
}

} // verus!
