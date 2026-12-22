//! No statement but CREATE INDEX and DROP INDEX tells which indexes there are, but for what is UNIQUE: on databases that differ in
//! their other indexes only, it gives the same result, and databases that differ in those only.
use crate::ast::*;
use crate::cases::*;
use crate::sem::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// A UNIQUE index forbids that two rows have the same in the columns `cs`.
pub open spec fn uniq_on(idx: Seq<SIndex>, cs: Seq<usize>) -> bool {
    exists|k: int| 0 <= k < idx.len() && (#[trigger] idx[k]).uniq && idx[k].cols == cs
}

/// The same columns, the same primary key, and the same is UNIQUE.
pub open spec fn alike_schemas(a: SSchema, b: SSchema) -> bool {
    a.cols == b.cols && a.pk == b.pk && forall|cs: Seq<usize>| #[trigger] uniq_on(a.idx, cs) <==> uniq_on(b.idx, cs)
}

/// `a` and `b` differ in their indexes that are not UNIQUE at most.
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

/// What one forbids the other does.
proof fn lemma_blind_clash(a: SSchema, b: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        alike_schemas(a, b),
        taken(a, rs, r),
    ensures
        taken(b, rs, r),
{
    if has_key(a, rs, key_of(a, r)) {
        let i = choose|i: int| 0 <= i < rs.len() && key_of(a, #[trigger] rs[i]) == key_of(a, r);
        assert(key_of(b, rs[i]) == key_of(b, r));
    } else {
        let k = choose|k: int| 0 <= k < a.idx.len() && clashes(#[trigger] a.idx[k], rs, r);
        let x = a.idx[k];
        let i = choose|i: int| 0 <= i < rs.len() && #[trigger] clash(x, rs[i], r);
        assert(uniq_on(a.idx, x.cols));
        assert(uniq_on(b.idx, x.cols));
        let j = choose|j: int| 0 <= j < b.idx.len() && (#[trigger] b.idx[j]).uniq && b.idx[j].cols == x.cols;
        assert(clash(b.idx[j], rs[i], r));
        assert(clashes(b.idx[j], rs, r));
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
        if taken(a, rs, new[0]) {
            lemma_blind_clash(a, b, rs, new[0]);
        }
        if taken(b, rs, new[0]) {
            lemma_blind_clash(b, a, rs, new[0]);
        }
        lemma_blind_insert_all(a, b, insert_key(a, rs, new[0]), new.skip(1));
    }
}

/// All tables of a FROM clause exist.
spec fn known(ts: Seq<Name>, db: SDb) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> db.dom().contains(#[trigger] ts[i])
}

spec fn all_known(tables: Seq<Name>, steps: Seq<SStep>, a: SDb) -> bool {
    &&& known(tables, a)
    &&& forall|i: int| 0 <= i < steps.len() ==> a.dom().contains((#[trigger] steps[i]).table)
}

proof fn lemma_blind_table(f: SFrom, t: STableRef, on: Option<SExpr>, left: bool, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(f.tables, f.steps, a),
    ensures
        add_table(f, t, on, left, params, a) == add_table(f, t, on, left, params, b),
        add_table(f, t, on, left, params, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
{
    hide(bind_cond);
    assert(a.dom().contains(t.table) <==> b.dom().contains(t.table));
}

proof fn lemma_blind_joins(f: SFrom, js: Seq<SJoinItem>, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(f.tables, f.steps, a),
    ensures
        add_joins(f, js, params, a) == add_joins(f, js, params, b),
        add_joins(f, js, params, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
    decreases js.len(),
{
    hide(add_table);
    if js.len() > 0 {
        lemma_blind_table(f, js[0].t, js[0].on, is_left(js[0].kind), params, a, b);
        if let Ok(g) = add_table(f, js[0].t, js[0].on, is_left(js[0].kind), params, a) {
            lemma_blind_joins(g, js.skip(1), params, a, b);
        }
    }
}

proof fn lemma_blind_from(q: SSelect, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_from(q, params, a) == bind_from(q, params, b),
        bind_from(q, params, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
{
    hide(add_table);
    hide(add_joins);
    if let Some(t) = q.from {
        lemma_blind_table(from0(), t, None, false, params, a, b);
        if let Ok(f) = add_table(from0(), t, None, false, params, a) {
            lemma_blind_joins(f, q.joins, params, a, b);
        }
    }
}

proof fn lemma_blind_bind(q: SSelect, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_select(q, params, a) == bind_select(q, params, b),
        bind_select(q, params, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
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

proof fn lemma_blind_rows(ws: Seq<SRow>, s: SStep, a: SDb, b: SDb)
    requires
        alike(a, b),
        a.dom().contains(s.table),
    ensures
        join_rows(ws, s, a) == join_rows(ws, s, b),
    decreases ws.len(),
{
    hide(cross);
    hide(collect);
    if ws.len() > 0 {
        lemma_blind_rows(ws.drop_last(), s, a, b);
    }
}

proof fn lemma_blind_steps(ws: Seq<SRow>, steps: Seq<SStep>, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(Seq::empty(), steps, a),
    ensures
        join_steps(ws, steps, a) == join_steps(ws, steps, b),
    decreases steps.len(),
{
    hide(join_rows);
    if steps.len() > 0 {
        lemma_blind_rows(ws, steps[0], a, b);
        assert(a.dom().contains(steps[0].table));
        assert forall|i: int| 0 <= i < steps.skip(1).len() implies a.dom().contains((#[trigger] steps.skip(1)[i]).table) by {
            assert(steps.skip(1)[i] == steps[i + 1]);
        }
        if let Ok(r) = join_rows(ws, steps[0], a) {
            lemma_blind_steps(r, steps.skip(1), a, b);
        }
    }
}

proof fn lemma_blind_run(q: SQuery, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(q.tables, q.steps, a),
    ensures
        run_query(q, a) == run_query(q, b),
{
    hide(cross);
    hide(collect);
    hide(group_rows);
    hide(finish);
    hide(join_steps);
    hide(end_query);
    if let Ok(ws) = collect(base_stage(q), product(q, a)) {
        lemma_blind_steps(ws, q.steps, a, b);
    }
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
        SStmt::Create { name, cols, cons } => {
            lemma_sem_create(name, cols, cons, params, a);
            lemma_sem_create(name, cols, cons, params, b);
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
        SStmt::AddColumn { table, word, col } => {
            lemma_sem_alter(table, word, col, params, a);
            lemma_sem_alter(table, word, col, params, b);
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
