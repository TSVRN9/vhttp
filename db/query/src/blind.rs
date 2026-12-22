//! No statement but CREATE INDEX and DROP INDEX tells which indexes there are: on databases that differ in their indexes only, it
//! gives the same result, and databases that differ in their indexes only.
use crate::ast::*;
use crate::cases::*;
use crate::sem::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

pub open spec fn alike_schemas(a: SSchema, b: SSchema) -> bool {
    a.cols == b.cols && a.pk == b.pk
}

/// `a` and `b` differ in their indexes at most.
pub open spec fn alike(a: SDb, b: SDb) -> bool {
    &&& forall|n: Name| #[trigger] a.dom().contains(n) <==> b.dom().contains(n)
    &&& forall|n: Name| #[trigger] a.dom().contains(n) ==> a[n].rows == b[n].rows && alike_schemas(a[n].schema, b[n].schema)
}

/// The same error, or the same result with databases that are alike.
pub open spec fn alike_ends(x: Res<(SDb, SOut)>, y: Res<(SDb, SOut)>) -> bool {
    match (x, y) {
        (Ok(v), Ok(w)) => v.1 == w.1 && alike(v.0, w.0),
        (Err(e), Err(f)) => e == f,
        _ => false,
    }
}

proof fn lemma_blind_insert_key(a: SSchema, b: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        alike_schemas(a, b),
    ensures
        insert_key(a, rs, r) == insert_key(b, rs, r),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_blind_insert_key(a, b, rs.drop_last(), r);
    }
}

proof fn lemma_blind_insert_all(a: SSchema, b: SSchema, rs: Seq<SRow>, new: Seq<SRow>)
    requires
        alike_schemas(a, b),
    ensures
        insert_all(a, rs, new) == insert_all(b, rs, new),
    decreases new.len(),
{
    if new.len() > 0 {
        lemma_blind_insert_key(a, b, rs, new[0]);
        let k = key_of(a, new[0]);
        assert(k == key_of(b, new[0]));
        assert(has_key(a, rs, k) == has_key(b, rs, k)) by {
            assert(forall|i: int| 0 <= i < rs.len() ==> key_of(a, #[trigger] rs[i]) == key_of(b, rs[i]));
        }
        lemma_blind_insert_all(a, b, insert_key(a, rs, new[0]), new.skip(1));
    }
}

/// All tables of a FROM clause exist.
spec fn known(ts: Seq<Name>, db: SDb) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> db.dom().contains(#[trigger] ts[i])
}

proof fn lemma_blind_table(f: SFrom, t: STableRef, on: Option<SExpr>, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        known(f.tables, a),
    ensures
        add_table(f, t, on, params, a) == add_table(f, t, on, params, b),
        add_table(f, t, on, params, a) matches Ok(g) ==> known(g.tables, a),
{
    hide(bind_cond);
    assert(a.dom().contains(t.table) <==> b.dom().contains(t.table));
}

proof fn lemma_blind_joins(f: SFrom, js: Seq<SJoinItem>, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        known(f.tables, a),
    ensures
        add_joins(f, js, params, a) == add_joins(f, js, params, b),
        add_joins(f, js, params, a) matches Ok(g) ==> known(g.tables, a),
    decreases js.len(),
{
    hide(add_table);
    if js.len() > 0 {
        lemma_blind_table(f, js[0].t, js[0].on, params, a, b);
        if let Ok(g) = add_table(f, js[0].t, js[0].on, params, a) {
            lemma_blind_joins(g, js.skip(1), params, a, b);
        }
    }
}

proof fn lemma_blind_from(q: SSelect, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_from(q, params, a) == bind_from(q, params, b),
        bind_from(q, params, a) matches Ok(g) ==> known(g.tables, a),
{
    hide(add_table);
    hide(add_joins);
    if let Some(t) = q.from {
        lemma_blind_table(from0(), t, None, params, a, b);
        if let Ok(f) = add_table(from0(), t, None, params, a) {
            lemma_blind_joins(f, q.joins, params, a, b);
        }
    }
}

proof fn lemma_blind_bind(q: SSelect, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_select(q, params, a) == bind_select(q, params, b),
        bind_select(q, params, a) matches Ok(g) ==> known(g.tables, a),
{
    hide(bind_from);
    hide(bind_cond);
    hide(bind_group);
    hide(bind_order);
    hide(bind_items);
    hide(is_grouped);
    hide(bind_limit);
    lemma_blind_from(q, params, a, b);
}

proof fn lemma_blind_run(q: SQuery, a: SDb, b: SDb)
    requires
        alike(a, b),
        known(q.tables, a),
    ensures
        run_query(q, a) == run_query(q, b),
{
    hide(cross);
    hide(collect);
    hide(group_rows);
    hide(finish);
    assert(q.tables.map_values(|n: Name| a[n].rows) =~= q.tables.map_values(|n: Name| b[n].rows));
}

pub proof fn lemma_indexes_do_not_show(q: SStmt, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        !(q is CreateIndex),
        !(q is DropIndex),
    ensures
        alike_ends(sem(q, params, a), sem(q, params, b)),
{
    hide(sem);
    hide(make_schema);
    hide(plan_insert);
    hide(insert_all);
    hide(bind_update);
    hide(bind_select);
    hide(run_query);
    match q {
        SStmt::Create { name, cols, pk } => {
            lemma_sem_create(name, cols, pk, params, a);
            lemma_sem_create(name, cols, pk, params, b);
        },
        SStmt::Drop { name } => {
            lemma_sem_drop(name, params, a);
            lemma_sem_drop(name, params, b);
        },
        SStmt::Insert { table, cols, rows } => {
            lemma_sem_insert(table, cols, rows, params, a);
            lemma_sem_insert(table, cols, rows, params, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let (s, t) = (a[table], b[table]);
                assert(plan_insert(s, table, cols, rows, params) == plan_insert(t, table, cols, rows, params)) by {
                    reveal(plan_insert);
                }
                if let Ok(new) = plan_insert(s, table, cols, rows, params) {
                    lemma_blind_insert_all(s.schema, t.schema, s.rows, new);
                }
            }
        },
        SStmt::Select(s) => {
            lemma_sem_select(s, params, a);
            lemma_sem_select(s, params, b);
            lemma_blind_bind(s, params, a, b);
            if let Ok(g) = bind_select(s, params, a) {
                lemma_blind_run(g, a, b);
            }
        },
        SStmt::Update { table, sets, wher } => {
            lemma_sem_update(table, sets, wher, params, a);
            lemma_sem_update(table, sets, wher, params, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let (s, t) = (a[table], b[table]);
                assert(bind_update(s, table, sets, wher, params) == bind_update(t, table, sets, wher, params)) by {
                    reveal(bind_update);
                }
                if let Ok((pred, out)) = bind_update(s, table, sets, wher, params) {
                    if let Ok(new) = collect(SStage { pred, out, cap: None }, s.rows) {
                        lemma_blind_insert_all(s.schema, t.schema, crate::change::kept(pred, s.rows), new);
                    }
                }
            }
        },
        SStmt::Delete { table, wher } => {
            lemma_sem_delete(table, wher, params, a);
            lemma_sem_delete(table, wher, params, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
        },
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => {
            lemma_sem_txn(params, a);
            lemma_sem_txn(params, b);
        },
        _ => {},
    }
}

} // verus!
