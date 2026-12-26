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

/// The rows `new` put into the table `n`.
pub open spec fn inserted(db: SDb, n: Name, new: Seq<SRow>) -> Res<(SDb, nat)> {
    match insert_all(db[n].schema, db[n].rows, new) {
        Err(e) => Err(e),
        Ok(rs) => Ok((with_rows(db, n, rs), new.len())),
    }
}

pub proof fn lemma_sem_insert(n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Insert { table: n, cols, rows: rws }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match plan_insert(db[n], n, cols, rws, args) {
                Err(e) => Err(e),
                Ok(new) => out_count(checked(inserted(db, n, new))),
            }
        },
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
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
                Ok(new) => out_count(checked(inserted(db, n, new))),
            }
        },
{
    hide(insert_all);
    hide(comp_rows);
    hide(with_rows);
    hide(collect);
}

pub proof fn lemma_sem_upsert(src: SStmt, on: SOn, args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Upsert { src: Box::new(src), on }, args, db) == out_count(checked(upsert_sem(src, on, args, db))),
{
    hide(comp_rows);
    hide(insert_all);
    hide(collect);
}

pub proof fn lemma_sem_update(n: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        sem_one(SStmt::Update { table: n, sets, wher }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_update(db[n], n, sets, wher, args) {
                Err(e) => Err(e),
                Ok((pred, out)) => out_count(checked(crate::cost::updated(db, n, pred, out))),
            }
        },
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
    hide(bind_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

/// The UPDATE, or without `sets` the DELETE.
pub open spec fn change_stmt(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>) -> SStmt {
    match sets {
        Some(sets) => SStmt::Update { table: n, sets, wher },
        None => SStmt::Delete { table: n, wher },
    }
}

pub proof fn lemma_sem_each(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        any_waits(args.subs),
    ensures
        sem_one(change_stmt(n, sets, wher), args, db) == out_count(ended_as(sets is Some, each_sem(n, sets, wher, args, db))),
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
    hide(bind_update);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_sem_delete(n: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        sem_one(SStmt::Delete { table: n, wher }, args, db) == if !db.dom().contains(n) {
            Err(SqlErr::NoSuchTable)
        } else {
            match bind_cond(wher, Cx { scope: scope_of(n, db[n].schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
                Err(e) => Err(e),
                Ok(w) => out_count(settled(crate::cost::deleted(db, n, w.e))),
            }
        },
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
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
    hide(insert_all);
    hide(comp_rows);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
}

pub proof fn lemma_touched_put(s: SStmt, args: SArgs, db: SDb)
    requires
        s is Insert || s is InsertSelect,
    ensures
        touched(s, args, db) == proposed(s, args, db),
{
    hide(bind_cond);
    hide(bind_update);
    hide(collect);
    reveal(touched);
}

pub proof fn lemma_touched_upsert(src: SStmt, on: SOn, args: SArgs, db: SDb)
    ensures
        ({
            let n = into_table(src);
            touched(SStmt::Upsert { src: Box::new(src), on }, args, db) == match bind_on(db[n], n, on, args) {
                Err(e) => Err(e),
                Ok(cs) => match proposed(src, args, db) {
                    Err(e) => Err(e),
                    Ok(new) => match up_all(db[n], n, new, on.act, cs, args) {
                        Err(e) => Err(e),
                        Ok(_) => Ok(up_wrote(db[n], n, new, on.act, cs, args)),
                    },
                },
            }
        }),
{
    hide(bind_cond);
    hide(bind_update);
    hide(collect);
    reveal(touched);
}

pub proof fn lemma_touched_update(n: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        touched(SStmt::Update { table: n, sets, wher }, args, db) == match bind_update(db[n], n, sets, wher, args) {
            Err(e) => Err(e),
            Ok((pred, out)) => collect(SStage { pred, out, cap: None }, db[n].rows),
        },
{
    hide(bind_cond);
    hide(bind_update);
    hide(collect);
    reveal(touched);
}

pub proof fn lemma_touched_delete(n: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        touched(SStmt::Delete { table: n, wher }, args, db) == match bind_cond(
            wher,
            Cx { scope: scope_of(n, db[n].schema.cols), args, group: None, cols: Seq::empty() },
            Seq::empty(),
        ) {
            Err(e) => Err(e),
            Ok(w) => match collect(SStage { pred: w.e, out: Seq::empty(), cap: None }, db[n].rows) {
                Err(e) => Err(e),
                Ok(_) => Ok(db[n].rows.filter(|r: SRow| is_hit(w.e, r))),
            },
        },
{
    hide(bind_cond);
    hide(bind_update);
    hide(collect);
    reveal(touched);
}

pub proof fn lemma_touched_each(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        any_waits(args.subs),
    ensures
        touched(change_stmt(n, sets, wher), args, db) == match each_changes(db[n], n, sets, wher, args, db) {
            Err(e) => Err(e),
            Ok((new, gone)) => Ok(if sets is Some { new } else { gone }),
        },
{
    hide(bind_cond);
    hide(bind_update);
    hide(collect);
    reveal(touched);
}

pub proof fn lemma_sem_txn(args: SArgs, db: SDb)
    ensures
        sem_one(SStmt::Begin, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem_one(SStmt::Commit, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
        sem_one(SStmt::Rollback, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::TxnControl),
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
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
                Ok(sc) => match add_links(sc, name, col_fks(cols) + tab_fks(cons), db) {
                    Err(e) => Err(e),
                    Ok(schema) => Ok((adopted(db.insert(name, STable { schema, rows: Seq::empty() }), schema.links, name), SOut::Done)),
                },
            }
        },
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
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
        } else if without(db[name].schema.kids, name).len() > 0 {
            Err(SqlErr::ForeignKey)
        } else {
            Ok((disowned(db, db[name].schema.links, name).remove(name), SOut::Done))
        },
{
    hide(make_schema);
    hide(insert_all);
    hide(comp_rows);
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
    hide(insert_all);
    hide(comp_rows);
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
    hide(insert_all);
    hide(comp_rows);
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
    hide(insert_all);
    hide(comp_rows);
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
    hide(insert_all);
    hide(comp_rows);
    hide(bind_update);
    hide(run_update);
    hide(bind_cond);
    hide(collect);
    hide(with_rows);
    hide(ix_pos);
    hide(with_idx);
}

} // verus!
