//! `sem::sem`, one statement at a time.
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::kept;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_sem_insert(n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Insert { table: n, cols, rows: rws }, params, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match plan_insert(db[n], n, cols, rws, params) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_update(n: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Update { table: n, sets, wher }, params, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_update(db[n], n, sets, wher, params) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_delete(n: Name, wher: Option<SExpr>, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Delete { table: n, wher }, params, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_cond(wher, Cx { scope: scope_of(n, db[n].schema.cols), params, group: None }, Seq::empty()) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_select(q: SSelect, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Select(q), params, db) == match bind_select(q, params, db) {
            Err(e) => Err(e),
            Ok(b) => match run_query(b, db) {
                Err(e) => Err(e),
                Ok(rs) => Ok((db, SOut::Rows(b.names, rs))),
            },
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_txn(params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Begin, params, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem(SStmt::Commit, params, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem(SStmt::Rollback, params, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_bind_from_err(q: SSelect, params: Seq<SVal>, db: SDb)
    ensures
        bind_from(q, params, db) matches Err(e) ==> bind_select(q, params, db) == Err::<SQuery, SqlErr>(e),
{
    hide(bind_from);
    hide(bind_cond);
    hide(bind_group);
    hide(bind_order);
    hide(bind_items);
    hide(is_grouped);
    hide(bind_limit);
}

pub proof fn lemma_no_table(f: SFrom, t: STableRef, on: Option<SExpr>, left: bool, params: Seq<SVal>, db: SDb)
    ensures
        !db.dom().contains(t.table) ==> add_table(f, t, on, left, params, db) == Err::<SFrom, SqlErr>(SqlErr::NoSuchTable),
{
    hide(bind_cond);
}

pub proof fn lemma_sem_create(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Create { name, cols, cons }, params, db) == if db.dom().contains(name) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_drop(name: Name, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::Drop { name }, params, db) == if !db.dom().contains(name) {
            Err(SqlErr::NoSuchTable)
        } else {
            Ok((db.remove(name), SOut::Done))
        },
{
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_create_index(name: Name, table: Name, cols: Seq<Name>, uniq: bool, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::CreateIndex { name, table, cols, uniq }, params, db) == if !db.dom().contains(table) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
    hide(make_index);
    hide(uniq_rows);
    hide(with_idx);
}

#[verifier::spinoff_prover]
pub proof fn lemma_sem_alter(table: Name, word: bool, col: SColDef, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::AddColumn { table, word, col }, params, db) == if !db.dom().contains(table) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
    hide(new_col);
    hide(more_cols);
    hide(can_fill);
}

pub proof fn lemma_sem_drop_index(name: Name, table: Name, params: Seq<SVal>, db: SDb)
    ensures
        sem(SStmt::DropIndex { name, table }, params, db) == if !db.dom().contains(table) {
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
    hide(bind_select);
    hide(run_query);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(run_delete);
    hide(collect);
    hide(with_rows);
    hide(ix_pos);
    hide(with_idx);
}

} // verus!
