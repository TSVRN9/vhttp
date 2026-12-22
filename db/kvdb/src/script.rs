//! What the clients of a SQL database asked and were answered, and when that is what one client at a time would have got.
//! Only `db_query`'s `sem` gives statements their meaning here; no key, version or transaction number occurs.
#[cfg(verus_only)]
use crate::text::*;
#[allow(unused_imports)]
use db_query::meter::{free_of_charge, then, Cost};
#[allow(unused_imports)]
use db_query::sem::*;
#[allow(unused_imports)]
use db_query::val::*;
use vstd::prelude::*;

verus! {

/// One statement and its answer.
pub ghost struct Said {
    pub sql: Seq<u8>,
    pub params: Seq<SVal>,
    pub out: Res<SOut>,
}

/// The statements of one transaction, in order. The BEGIN and the COMMIT are not in it.
pub type Script = Seq<Said>;

/// The database after one statement on `db`, or `None` if the answer is not the one `sem` gives. A statement that is answered
/// with an error changes nothing.
pub open spec fn say(db: SDb, x: Said) -> Option<SDb> {
    match means(x.sql, x.params, db) {
        Ok(w) => if x.out == Ok::<SOut, SqlErr>(w.1) {
            Some(w.0)
        } else {
            None
        },
        Err(e) => if x.out == Err::<SOut, SqlErr>(e) {
            Some(db)
        } else {
            None
        },
    }
}

pub open spec fn run(db: SDb, s: Script) -> Option<SDb>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(db)
    } else {
        match run(db, s.drop_last()) {
            Some(d) => say(d, s.last()),
            None => None,
        }
    }
}

/// What the statements that ran have cost, over the life of the database handle: how many there were, and what they asked of the
/// store below (`db_query::meter`). A count only grows where a statement is run (`stmt::statement`).
pub ghost struct Toll {
    pub runs: nat,
    pub reads: nat,
    pub writes: nat,
    pub cmps: nat,
}

/// From `a` to `b` at most `n` statements ran, for no more than `c`.
pub open spec fn within(a: Toll, b: Toll, n: nat, c: Cost) -> bool {
    &&& a.runs <= b.runs <= a.runs + n
    &&& a.reads <= b.reads <= a.reads + c.reads
    &&& a.writes <= b.writes <= a.writes + c.writes
    &&& a.cmps <= b.cmps <= a.cmps + c.cmps
}

/// The most that running `s` once on `db` costs, each statement on what the ones before it lead to; none runs after one whose
/// answer is another.
pub open spec fn run_cost(db: SDb, s: Script) -> Cost
    decreases s.len(),
{
    if s.len() == 0 {
        free_of_charge()
    } else {
        let c = run_cost(db, s.drop_last());
        match run(db, s.drop_last()) {
            Some(d) => then(c, costs(s.last().sql, s.last().params, d)),
            None => c,
        }
    }
}

pub proof fn lemma_run_cost(db: SDb, s: Script, n: int, a: Toll, b: Toll)
    requires
        0 <= n <= s.len(),
        within(a, b, n as nat, run_cost(db, s.take(n))),
    ensures
        within(a, b, s.len(), run_cost(db, s)),
    decreases s.len() - n,
{
    if n < s.len() {
        assert(s.take(n + 1).drop_last() =~= s.take(n));
        lemma_run_cost(db, s, n + 1, a, b);
    } else {
        assert(s.take(n) =~= s);
    }
}

/// Whole transactions, one after the other.
pub open spec fn run_all(db: SDb, ss: Seq<Script>) -> Option<SDb>
    decreases ss.len(),
{
    if ss.len() == 0 {
        Some(db)
    } else {
        match run_all(db, ss.drop_last()) {
            Some(d) => run(d, ss.last()),
            None => None,
        }
    }
}

/// Everything asked and answered since the database was opened.
pub ghost struct Log {
    pub first: SDb,
    /// The committed transactions that wrote, in the order of their commits.
    pub done: Seq<Script>,
    /// Every other transaction that has ended: those that only read, and those that were given up. Each with the number of
    /// `done` it came after, which are those that had committed when it began.
    pub others: Seq<(nat, Script)>,
}

/// `s` got its answers from the database after the first `n` of `done`.
pub open spec fn saw(l: Log, n: nat, s: Script) -> bool {
    n <= l.done.len() && (run_all(l.first, l.done.take(n as int)) matches Some(d) && run(d, s) is Some)
}

/// The transactions that wrote, run one at a time in the order of their commits, give every answer that was given and end in
/// `now`; and every other transaction, given up or not, also saw one state of that order.
pub open spec fn accounts(l: Log, now: SDb) -> bool {
    &&& run_all(l.first, l.done) == Some(now)
    &&& forall|i: int| 0 <= i < l.others.len() ==> saw(l, (#[trigger] l.others[i]).0, l.others[i].1)
}

/// `d` is what all transactions of the log but the last lead to.
pub open spec fn without_last(l: Log, d: SDb) -> bool {
    l.done.len() > 0 && run_all(l.first, l.done.drop_last()) == Some(d)
}

/// `b` is `a` with more transactions.
pub open spec fn grows(a: Log, b: Log) -> bool {
    &&& b.first == a.first
    &&& a.done.is_prefix_of(b.done)
    &&& a.others.is_prefix_of(b.others)
}

pub proof fn lemma_run_push(db: SDb, s: Script, x: Said)
    requires
        run(db, s) is Some,
    ensures
        run(db, s.push(x)) == say(run(db, s)->0, x),
{
    assert(s.push(x).drop_last() =~= s);
}

/// One more committed transaction that wrote.
pub proof fn lemma_done(l: Log, now: SDb, s: Script, next: SDb)
    requires
        accounts(l, now),
        run(now, s) == Some(next),
    ensures
        accounts(Log { done: l.done.push(s), ..l }, next),
        grows(l, Log { done: l.done.push(s), ..l }),
{
    let m = Log { done: l.done.push(s), ..l };
    assert(m.done.drop_last() =~= l.done);
    assert forall|i: int| 0 <= i < m.others.len() implies saw(m, (#[trigger] m.others[i]).0, m.others[i].1) by {
        let n = l.others[i].0;
        assert(saw(l, n, l.others[i].1));
        assert(m.done.take(n as int) =~= l.done.take(n as int));
    }
}

/// One more of the others.
pub proof fn lemma_other(l: Log, now: SDb, n: nat, s: Script)
    requires
        accounts(l, now),
        saw(l, n, s),
    ensures
        accounts(Log { others: l.others.push((n, s)), ..l }, now),
        grows(l, Log { others: l.others.push((n, s)), ..l }),
{
    let m = Log { others: l.others.push((n, s)), ..l };
    assert forall|i: int| 0 <= i < m.others.len() implies saw(m, (#[trigger] m.others[i]).0, m.others[i].1) by {
        if i < l.others.len() {
            assert(m.others[i] == l.others[i]);
            assert(saw(l, l.others[i].0, l.others[i].1));
        }
    }
}

/// One more statement with the answer that `sem` gives, `e` being the database after it.
pub proof fn lemma_run_say(s0: SDb, s: Script, d: SDb, sql: Seq<u8>, params: Seq<SVal>, out: Res<SOut>, e: SDb)
    requires
        run(s0, s) == Some(d),
        match means(sql, params, d) {
            Ok(w) => out == Ok::<SOut, SqlErr>(w.1) && e == w.0,
            Err(x) => out == Err::<SOut, SqlErr>(x) && e == d,
        },
    ensures
        run(s0, s.push(Said { sql, params, out })) == Some(e),
{
    lemma_run_push(s0, s, Said { sql, params, out });
}

} // verus!
