//! `sem::sem`, one statement at a time.
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::kept;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_sem_insert(n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Insert { table: n, cols, rows: rws }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match plan_insert(db[n], n, cols, rws, args) {
                Err(e) => Err(e),
                Ok(new) => match insert_all(db[n].schema, db[n].rows, new) {
                    Err(e) => Err(e),
                    Ok(rs) => Ok((with_rows(db, n, rs), SOut::Count(new.len()))),
                },
            }
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_insert_select(n: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::InsertSelect { table: n, cols, q }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match plan_select(db[n].schema, n, cols, q, args, db) {
                Err(e) => Err(e),
                Ok(new) => match insert_all(db[n].schema, db[n].rows, new) {
                    Err(e) => Err(e),
                    Ok(rs) => Ok((with_rows(db, n, rs), SOut::Count(new.len()))),
                },
            }
        },
{
    hide(plan_select);
    hide(insert_all);
    hide(comp_rows);
    hide(with_rows);
    hide(collect);
}

pub proof fn lemma_sem_upsert(src: SStmt, on: SOn, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Upsert { src: Box::new(src), on }, args, db) == out_count(upsert_sem(src, on, args, db)),
{
    hide(upsert_sem);
    hide(comp_rows);
    hide(insert_all);
    hide(collect);
}

pub proof fn lemma_sem_update(n: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Update { table: n, sets, wher }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_update(db[n], n, sets, wher, args) {
                Err(e) => Err(e),
                Ok((pred, out)) => match collect(SStage { pred, out, cap: None }, db[n].rows) {
                    Err(e) => Err(e),
                    Ok(new) => match insert_all(db[n].schema, kept(pred, db[n].rows), new) {
                        Err(e) => Err(e),
                        Ok(rows) => Ok((with_rows(db, n, rows), SOut::Count(new.len()))),
                    },
                },
            }
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_delete(n: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Delete { table: n, wher }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_cond(wher, Cx { scope: scope_of(n, db[n].schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
                Err(e) => Err(e),
                Ok(w) => match collect(SStage { pred: w.e, out: Seq::empty(), cap: None }, db[n].rows) {
                    Err(e) => Err(e),
                    Ok(new) => Ok((with_rows(db, n, kept(w.e, db[n].rows)), SOut::Count(new.len()))),
                },
            }
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
    reveal(delete_sem);
}

pub proof fn lemma_sem_select(q: SComp, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Select(q), args, db) == match comp_rows(q, None, args, db) {
            Err(e) => Err(e),
            Ok((b, rs)) => Ok((db, SOut::Rows(b.names, rs))),
        },
{
    hide(comp_rows);
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_txn(args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Begin, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem_one(SStmt::Commit, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem_one(SStmt::Rollback, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_no_table(f: SFrom, t: STableRef, on: Option<SExpr>, kind: JoinKind, args: SArgs, db: SDb)
    ensures
        !db.dom().contains(t.table) ==> add_table(f, t, on, kind, args, db) == Err::<SFrom, SqlErr>(SqlErr::NoSuchTable),
{
    hide(bind_cond);
}

pub proof fn lemma_sem_create(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Create { name, cols, cons }, args, db) == if db.dom().contains(name) {
            Err(SqlErr::TableExists)
        } else if name.len() > MAX_NAME {
            Err(SqlErr::TooMany)
        } else {
            match make_schema(cols, cons) {
                Err(e) => Err(e),
                Ok(schema) => Ok((db.insert(name, STable { schema, rows: Seq::empty() }), SOut::Done)),
            }
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_drop(name: Name, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Drop { name }, args, db) == if !db.dom().contains(name) {
            Err(SqlErr::NoSuchTable)
        } else {
            Ok((db.remove(name), SOut::Done))
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_create_index(name: Name, table: Name, cols: Seq<Name>, uniq: bool, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::CreateIndex { name, table, cols, uniq }, args, db) == if !db.dom().contains(table) {
            Err(SqlErr::NoSuchTable)
        } else {
            match make_index(db[table].schema, table, name, cols, uniq) {
                Err(e) => Err(e),
                Ok(x) => if !uniq_rows(x, db[table].rows) {
                    Err(SqlErr::Unique)
                } else {
                    Ok((with_idx(db, table, db[table].schema.idx.push(x)), SOut::Done))
                },
            }
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
    hide(make_index);
    hide(uniq_rows);
    hide(with_idx);
}

#[verifier::spinoff_prover]
pub proof fn lemma_sem_alter(table: Name, word: bool, col: SColDef, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::AddColumn { table, word, col }, args, db) == if !db.dom().contains(table) {
            Err(SqlErr::NoSuchTable)
        } else {
            match new_col(db[table].schema.cols, col) {
                Err(e) => Err(e),
                Ok(c) => if can_fill(db[table], c) {
                    Ok((db.insert(table, more_cols(db[table], c)), SOut::Done))
                } else {
                    Err(SqlErr::NotNull)
                },
            }
        },
{
    hide(make_schema);
    hide(make_index);
    hide(uniq_rows);
    hide(with_idx);
    hide(ix_pos);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
    hide(new_col);
    hide(more_cols);
    hide(can_fill);
    reveal(add_column_sem);
}

#[verifier::spinoff_prover]
pub proof fn lemma_sem_reshape(table: Name, act: SAlter, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Alter { table, act }, args, db) == out_done(alter_sem(table, act, db)),
{
    hide(make_schema);
    hide(make_index);
    hide(uniq_rows);
    hide(with_idx);
    hide(ix_pos);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_drop_index(name: Name, table: Name, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::DropIndex { name, table }, args, db) == if !db.dom().contains(table) {
            Err(SqlErr::NoSuchTable)
        } else if ix_pos(db[table].schema.idx, name) >= db[table].schema.idx.len() {
            Err(SqlErr::NoSuchIndex)
        } else {
            Ok((with_idx(db, table, db[table].schema.idx.remove(ix_pos(db[table].schema.idx, name))), SOut::Done))
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(comp_rows);
    hide(plan_select);
    hide(upsert_sem);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
    hide(ix_pos);
    hide(with_idx);
}

} // verus!
