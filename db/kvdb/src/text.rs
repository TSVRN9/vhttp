//! The text of a statement: what it means, and whether it is about transactions. The definitions are closed so that the proofs
//! above this do not carry the grammar.
#[allow(unused_imports)]
use db_query::ast::*;
#[cfg(verus_only)]
use db_query::exec::sem_text;
#[cfg(verus_only)]
use db_query::parse_stmt::is_text;
#[allow(unused_imports)]
use db_query::sem::*;
#[allow(unused_imports)]
use db_query::val::*;
use vstd::prelude::*;

verus! {

/// What `sem` says of the text `sql` on the database `db`: the database after it and the answer, or the error.
pub closed spec fn means(sql: Seq<u8>, params: Seq<SVal>, db: SDb) -> Res<(SDb, SOut)> {
    sem_text(sql, params, db)
}

pub proof fn lemma_means(sql: Seq<u8>, params: Seq<SVal>, db: SDb)
    ensures
        means(sql, params, db) == sem_text(sql, params, db),
{
}

/// The three statements that are about transactions.
pub ghost enum Word {
    Begin,
    Commit,
    Rollback,
    /// Every other text, a wrong one too.
    Other,
}

pub closed spec fn word(sql: Seq<u8>) -> Word {
    if is_text(sql, SStmt::Begin) {
        Word::Begin
    } else if is_text(sql, SStmt::Commit) {
        Word::Commit
    } else if is_text(sql, SStmt::Rollback) {
        Word::Rollback
    } else {
        Word::Other
    }
}

/// `q` is the statement the text is, or `None` if it is none.
pub closed spec fn reads_as(sql: Seq<u8>, q: Option<Stmt>) -> bool {
    match q {
        Some(q) => forall|p: SStmt| is_text(sql, p) <==> p == q@,
        None => forall|p: SStmt| !is_text(sql, p),
    }
}

/// What the parser says of a text.
pub proof fn lemma_reads(sql: Seq<u8>, q: Option<Stmt>)
    requires
        match q {
            Some(q) => forall|p: SStmt| is_text(sql, p) <==> p == q@,
            None => forall|p: SStmt| !is_text(sql, p),
        },
    ensures
        reads_as(sql, q),
        word(sql) == (match q {
            Some(Stmt::Begin) => Word::Begin,
            Some(Stmt::Commit) => Word::Commit,
            Some(Stmt::Rollback) => Word::Rollback,
            _ => Word::Other,
        }),
{
}

pub proof fn lemma_text(sql: Seq<u8>, q: Option<Stmt>, params: Seq<SVal>, d: SDb)
    requires
        reads_as(sql, q),
    ensures
        means(sql, params, d) == (match q {
            Some(q) => sem(q@, params, d),
            None => Err(SqlErr::Syntax),
        }),
{
    if let Some(q) = q {
        assert(is_text(sql, q@));
    }
}

} // verus!
