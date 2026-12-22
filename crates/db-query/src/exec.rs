//! `execute`: a statement run on an `OrderedMap`, proved to return exactly what `sem::sem` says and to leave the map holding
//! exactly the database that `sem::sem` says.
use crate::ast::*;
use crate::bind::*;
use crate::cases::*;
use crate::change::*;
use crate::dml::*;
use crate::eval::*;
use crate::layout::*;
use crate::map::*;
use crate::parse_stmt::*;
use crate::query::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// The result of a statement.
pub enum Out {
    /// CREATE and DROP.
    Done,
    /// INSERT, UPDATE and DELETE: how many rows.
    Count(u64),
    /// SELECT: the names of the columns, and the rows.
    Rows(Vec<Vec<u8>>, Vec<Row>),
}

impl View for Out {
    type V = SOut;

    open spec fn view(&self) -> SOut {
        match *self {
            Out::Done => SOut::Done,
            Out::Count(n) => SOut::Count(n as nat),
            Out::Rows(n, r) => SOut::Rows(names(n@), rows(r@)),
        }
    }
}

/// The meaning of a text: of the statement it is, or a syntax error. (A text is at most one statement: `parse_stmt::lemma_unambiguous`.)
pub open spec fn sem_text(s: Seq<u8>, params: Seq<SVal>, db: SDb) -> Res<(SDb, SOut)> {
    if exists|q: SStmt| is_text(s, q) {
        sem(choose|q: SStmt| is_text(s, q), params, db)
    } else {
        Err(SqlErr::Syntax)
    }
}

/// What a run may do, `want` being the meaning: give that result and hold that database; or give that error and change nothing;
/// or report a failure of the map, which then has failed.
pub open spec fn ran<M: OrderedMap>(m0: M, m1: M, db: SDb, want: Res<(SDb, SOut)>, r: Result<Out, DbErr<M::Error>>) -> bool {
    match r {
        Ok(o) => want matches Ok(w) && w.1 == o@ && ready(m1, w.0),
        Err(DbErr::Sql(e)) => want == Err::<(SDb, SOut), SqlErr>(e) && ready(m1, db) && m1.view() == m0.view(),
        Err(DbErr::Store(_)) => broken(m1),
    }
}

// ---- the schema that CREATE TABLE makes ----

proof fn lemma_find_col(sc: Scope, q: Option<Name>, n: Name, i: int)
    requires
        0 <= i,
    ensures
        find_col(sc, q, n, i) matches Some(j) ==> i <= j < sc.len(),
    decreases sc.len() - i,
{
    if i < sc.len() && !col_matches(sc[i], q, n) {
        lemma_find_col(sc, q, n, i + 1);
    }
}

proof fn lemma_bind_cols_ok(sc: Scope, ns: Seq<Name>)
    requires
        sc.len() <= usize::MAX,
    ensures
        bind_cols(sc, ns) matches Ok(v) ==> v.len() == ns.len() && v.no_duplicates() && forall|i: int|
            0 <= i < v.len() ==> #[trigger] v[i] < sc.len(),
    decreases ns.len(),
{
    if ns.len() > 0 {
        lemma_bind_cols_ok(sc, ns.drop_last());
        lemma_find_col(sc, None, ns.last(), 0);
        if let Ok(v) = bind_cols(sc, ns.drop_last()) {
            if let Ok(i) = resolve(sc, None, ns.last()) {
                lemma_pos_of(v, i as usize);
            }
        }
    }
}

proof fn lemma_no_more_than(s: Seq<usize>, n: nat)
    requires
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < n,
    ensures
        s.len() <= n,
{
    let t = s.map_values(|x: usize| x as int);
    assert(t.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i] != t[j] by {
            assert(s[i] != s[j]);
        }
    }
    t.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(t.to_set().subset_of(vstd::set_lib::set_int_range(0, n as int)));
    vstd::set_lib::lemma_len_subset(t.to_set(), vstd::set_lib::set_int_range(0, n as int));
}

pub proof fn lemma_make_schema(cols: Seq<SColDef>, pk: Seq<Name>)
    ensures
        make_schema(cols, pk) matches Ok(sc) ==> schema_wf(sc),
{
    if let Ok(sc) = make_schema(cols, pk) {
        let pc = plain_cols(cols);
        let scope = scope_of(Seq::empty(), pc);
        let ns = if pk.len() > 0 {
            pk
        } else {
            col_pks(cols)
        };
        lemma_bind_cols_ok(scope, ns);
        lemma_no_more_than(sc.pk, scope.len());
        assert(sc.pk.len() == ns.len());
        assert(sc.pk[0] < scope.len());
        assert forall|i: int, j: int| 0 <= i < j < sc.cols.len() implies (#[trigger] sc.cols[i]).name != (#[trigger] sc.cols[j]).name by {
            assert(sc.cols[i].name == cols[i].name && sc.cols[j].name == cols[j].name);
        }
        assert forall|i: int| 0 <= i < sc.pk.len() implies (#[trigger] sc.pk[i]) < sc.cols.len() && sc.cols[sc.pk[i] as int].not_null by {
            lemma_pos_of(sc.pk, sc.pk[i]);
        }
    }
}

// ---- statements ----

/// The table's rows, brought to the form in which `change` works on them.
proof fn lemma_at_table<M: OrderedMap>(m: M, db: SDb, n: Name)
    requires
        ready(m, db),
        db.dom().contains(n),
    ensures
        at_table(db, n, db[n].schema, head(true, n)),
        table_wf(tbl(db[n].schema, db[n].rows)),
        ready(m, with_rows(db, n, db[n].rows)),
{
    lemma_ready_wf(m, db, n);
    lemma_with_same(db, n);
    assert(tbl(db[n].schema, db[n].rows) == db[n]);
}

fn exec_create<M: OrderedMap>(m: &mut M, name: &Vec<u8>, cols: &Vec<ColDef>, pk: &Vec<Vec<u8>>, Ghost(params): Ghost<Seq<SVal>>, Ghost(
    db,
): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem(SStmt::Create { name: name@, cols: defsv(cols@), pk: names(pk@) }, params, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(make_schema);
    match load_schema(m, name, Ghost(db)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(Some(_)) => return Err(DbErr::Sql(SqlErr::TableExists)),
        Ok(None) => {},
    }
    proof {
        lemma_make_schema(defsv(cols@), names(pk@));
    }
    match make_schema_exec(cols, pk) {
        Err(e) => Err(DbErr::Sql(e)),
        Ok(sc) => match create_table(m, name, &sc, Ghost(db)) {
            Err(e) => Err(DbErr::Store(e)),
            Ok(_) => Ok(Out::Done),
        },
    }
}

/// The schema of a table that must exist.
fn need_schema<M: OrderedMap>(m: &mut M, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<Schema, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        match r {
            Ok(sc) => ready(*final(m), db) && final(m).view() == old(m).view() && db.dom().contains(name@) && sc@
                == db[name@].schema && at_table(db, name@, sc@, head(true, name@)),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && e == SqlErr::NoSuchTable
                && !db.dom().contains(name@),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(stores);
    match load_schema(m, name, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(None) => Err(DbErr::Sql(SqlErr::NoSuchTable)),
        Ok(Some(sc)) => {
            proof {
                lemma_at_table(*m, db, name@);
            }
            Ok(sc)
        },
    }
}

fn exec_drop<M: OrderedMap>(m: &mut M, name: &Vec<u8>, Ghost(params): Ghost<Seq<SVal>>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem(SStmt::Drop { name: name@ }, params, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    let sc = need_schema(m, name, Ghost(db))?;
    match drop_rows(m, name, &sc, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => Ok(Out::Done),
    }
}

fn exec_insert<M: OrderedMap>(
    m: &mut M,
    table: &Vec<u8>,
    cols: &Vec<Vec<u8>>,
    rws: &Vec<Vec<PExpr>>,
    params: &Vec<Value>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(
            *old(m),
            *final(m),
            db,
            sem(SStmt::Insert { table: table@, cols: names(cols@), rows: rowsv(rws@) }, vals(params@), db),
            r,
        ),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem);
    hide(plan_insert);
    hide(insert_all);
    proof {
        lemma_sem_insert(table@, names(cols@), rowsv(rws@), vals(params@), db);
    }
    let sc = need_schema(m, table, Ghost(db))?;
    let new = match plan_insert_exec(&sc, table, cols, rws, params, Ghost(db[table@])) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(v) => v,
    };
    let hd = head_exec(true, table);
    proof {
        lemma_at_table(*m, db, table@);
    }
    let ghost view0 = m.view();
    match insert_rows(m, &hd, &sc, &new, Ghost(table@), Ghost(db), Ghost(db[table@].rows)) {
        Ok(_) => Ok(Out::Count(new.len() as u64)),
        Err(DbErr::Store(e)) => Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            proof {
                lemma_with_same(db, table@);
                lemma_stores_map(view0, m.view(), db);
            }
            Err(DbErr::Sql(e))
        },
    }
}

/// The one table of an UPDATE or DELETE.
fn one_tab(hd: Vec<u8>, sc: Schema, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Vec<Tab>)
    requires
        at_table(db, n, sc@, hd@),
    ensures
        tabs_ok(r@, db),
        r@.len() == 1,
        r@[0].name@ == n,
        r@[0].schema@ == sc@,
        r@[0].head@ == hd@,
{
    let mut t: Vec<Tab> = Vec::new();
    t.push(Tab { name: Ghost(n), head: hd, schema: sc });
    t
}

/// Replaces the rows `gone`, which `pred` picked, by the rows `new`.
fn replace_rows<M: OrderedMap>(
    m: &mut M,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    new: &Vec<Row>,
    Ghost(pred): Ghost<SRExpr>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        rows(gone@) == hits(pred, db[n].rows),
        wide(gone@, sc@.cols.len()),
        wide(new@, sc@.cols.len()),
    ensures
        match r {
            Ok(_) => insert_all(sc@, kept(pred, db[n].rows), rows(new@)) matches Ok(rs) && ready(*final(m), with_rows(db, n, rs)),
            Err(DbErr::Sql(e)) => insert_all(sc@, kept(pred, db[n].rows), rows(new@)) == Err::<Seq<SRow>, SqlErr>(e) && ready(
                *final(m),
                db,
            ) && final(m).view() == old(m).view(),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(stores);
    hide(insert_all);
    hide(hits);
    hide(kept);
    let ghost view0 = m.view();
    let ghost rs = db[n].rows;
    let ghost base = kept(pred, rs);
    proof {
        lemma_at_table(*m, db, n);
        lemma_split(sc@, rs, pred);
        assert(rows(gone@).take(gone@.len() as int) =~= rows(gone@));
    }
    if let Err(e) = del_rows(m, hd, sc, gone, gone.len(), Ghost(n), Ghost(db), Ghost(base)) {
        return Err(DbErr::Store(e));
    }
    match insert_rows(m, hd, sc, new, Ghost(n), Ghost(db), Ghost(base)) {
        Ok(_) => Ok(()),
        Err(DbErr::Store(e)) => Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            if let Err(e) = put_rows(m, hd, sc, gone, Ghost(n), Ghost(db), Ghost(base)) {
                return Err(DbErr::Store(e));
            }
            proof {
                lemma_with_same(db, n);
                lemma_stores_map(view0, m.view(), db);
            }
            Err(DbErr::Sql(e))
        },
    }
}

fn exec_update<M: OrderedMap>(
    m: &mut M,
    table: &Vec<u8>,
    sets: &Vec<SetItem>,
    wher: &Option<PExpr>,
    params: &Vec<Value>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(
            *old(m),
            *final(m),
            db,
            sem(SStmt::Update { table: table@, sets: setsv(sets@), wher: oev(*wher) }, vals(params@), db),
            r,
        ),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem);
    hide(bind_update);
    hide(insert_all);
    hide(collect);
    hide(hits);
    hide(kept);
    let ghost n = table@;
    proof {
        lemma_sem_update(n, setsv(sets@), oev(*wher), vals(params@), db);
    }
    let sc = need_schema(m, table, Ghost(db))?;
    let (pred, out) = match bind_update_exec(&sc, table, sets, wher, params, Ghost(db[n])) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    let ghost p = rv(pred);
    let tabs = one_tab(head_exec(true, table), sc, Ghost(n), Ghost(db));
    let (new, old) = pick(m, &tabs, pred, out, Ghost(db))?;
    replace_rows(m, &tabs[0].head, &tabs[0].schema, &old, &new, Ghost(p), Ghost(n), Ghost(db))?;
    Ok(Out::Count(new.len() as u64))
}

/// Takes out the rows `gone`, which `pred` picked.
fn remove_rows<M: OrderedMap>(
    m: &mut M,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    Ghost(pred): Ghost<SRExpr>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        rows(gone@) == hits(pred, db[n].rows),
        wide(gone@, sc@.cols.len()),
    ensures
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, kept(pred, db[n].rows))),
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(hits);
    hide(kept);
    proof {
        lemma_at_table(*m, db, n);
        lemma_split(sc@, db[n].rows, pred);
        assert(rows(gone@).take(gone@.len() as int) =~= rows(gone@));
    }
    del_rows(m, hd, sc, gone, gone.len(), Ghost(n), Ghost(db), Ghost(kept(pred, db[n].rows)))
}

fn exec_delete<M: OrderedMap>(m: &mut M, table: &Vec<u8>, wher: &Option<PExpr>, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem(SStmt::Delete { table: table@, wher: oev(*wher) }, vals(params@), db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem);
    hide(bind_cond);
    hide(collect);
    hide(hits);
    hide(kept);
    let ghost n = table@;
    proof {
        lemma_sem_delete(n, oev(*wher), vals(params@), db);
    }
    let sc = need_schema(m, table, Ghost(db))?;
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, table, &sc.cols);
    assert(scopev(scope@) =~= scope_of(n, sc@.cols));
    let env = Env { scope: &scope, params, group: None };
    let pred = match bind_plain(wher, &env) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(p) => p,
    };
    let ghost p = rv(pred);
    let tabs = one_tab(head_exec(true, table), sc, Ghost(n), Ghost(db));
    let none: Vec<XExpr> = Vec::new();
    assert(rvs(none@) =~= Seq::empty());
    let (_, old) = pick(m, &tabs, pred, none, Ghost(db))?;
    match remove_rows(m, &tabs[0].head, &tabs[0].schema, &old, Ghost(p), Ghost(n), Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => Ok(Out::Count(old.len() as u64)),
    }
}

// ---- SELECT ----

pub open spec fn tab_names(tabs: Seq<Tab>) -> Seq<Name> {
    tabs.map_values(|t: Tab| t.name@)
}

/// Adds one table of the FROM clause.
fn exec_table<M: OrderedMap>(
    m: &mut M,
    f: From,
    tabs: &mut Vec<Tab>,
    t: &TableRef,
    on: &Option<PExpr>,
    params: &Vec<Value>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<From, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(old(tabs)@, db),
        tab_names(old(tabs)@) == f@.tables,
    ensures
        match r {
            Ok(g) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& tabs_ok(final(tabs)@, db)
                &&& tab_names(final(tabs)@) == g@.tables
                &&& add_table(f@, t@, oev(*on), vals(params@), db) == Ok::<SFrom, SqlErr>(g@)
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && add_table(
                f@,
                t@,
                oev(*on),
                vals(params@),
                db,
            ) == Err::<SFrom, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(stores);
    hide(schema_wf);
    hide(db_wf);
    hide(add_table);
    proof {
        lemma_no_table(f@, t@, oev(*on), vals(params@), db);
    }
    let sc = need_schema(m, &t.table, Ghost(db))?;
    let g = match add_table_exec(f, t, on, params, &sc, Ghost(db)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(g) => g,
    };
    let ghost prev = tabs@;
    tabs.push(Tab { name: Ghost(t.table@), head: head_exec(true, &t.table), schema: sc });
    assert(tab_names(tabs@) =~= tab_names(prev).push(t.table@));
    Ok(g)
}

pub open spec fn joinsv(s: Seq<JoinItem>) -> Seq<SJoinItem> {
    s.map_values(|x: JoinItem| x@)
}

/// `sem::bind_from`, and the tables to scan.
fn exec_from<M: OrderedMap>(m: &mut M, q: &Select, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (From, Vec<Tab>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        match r {
            Ok((f, tabs)) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& tabs_ok(tabs@, db)
                &&& tab_names(tabs@) == f@.tables
                &&& bind_from(q@, vals(params@), db) == Ok::<SFrom, SqlErr>(f@)
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && bind_from(q@, vals(params@), db)
                == Err::<SFrom, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(add_table);
    let mut tabs: Vec<Tab> = Vec::new();
    let mut f = from0_exec();
    assert(tab_names(tabs@) =~= Seq::empty());
    let first = match &q.from {
        None => return Ok((f, tabs)),
        Some(t) => t,
    };
    let ghost view0 = m.view();
    let none: Option<PExpr> = None;
    f = exec_table(m, f, &mut tabs, first, &none, params, Ghost(db))?;
    let ghost js = joinsv(q.joins@);
    let ghost p = vals(params@);
    let ghost want = bind_from(q@, p, db);
    let mut i = 0;
    assert(js.skip(0) =~= js);
    while i < q.joins.len()
        invariant
            ready(*m, db),
            m.view() == view0,
            i <= q.joins@.len(),
            js == joinsv(q.joins@),
            p == vals(params@),
            tabs_ok(tabs@, db),
            tab_names(tabs@) == f@.tables,
            want == bind_from(q@, p, db),
            want == add_joins(f@, js.skip(i as int), p, db),
            view0 == old(m).view(),
        decreases q.joins@.len() - i,
    {
        let j = &q.joins[i];
        assert(js.skip(i as int)[0] == j@);
        assert(js.skip(i as int).skip(1) =~= js.skip(i + 1));
        f = exec_table(m, f, &mut tabs, &j.t, &j.on, params, Ghost(db))?;
        i += 1;
    }
    Ok((f, tabs))
}

fn exec_select<M: OrderedMap>(m: &mut M, q: &Select, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem(SStmt::Select(q@), vals(params@), db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(bind_from);
    hide(stores);
    hide(run_query);
    hide(bind_select);
    hide(sem);
    proof {
        lemma_sem_select(q@, vals(params@), db);
        lemma_bind_from_err(q@, vals(params@), db);
    }
    let (f, tabs) = exec_from(m, q, params, Ghost(db))?;
    let b = match bind_select_exec(q, f, params, Ghost(db)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(b) => b,
    };
    proof {
        assert(tab_rows(tabs@, db) =~= b@.tables.map_values(|n: Name| db[n].rows)) by {
            assert(tab_names(tabs@) == b@.tables);
            assert forall|i: int| 0 <= i < tabs@.len() implies tab_rows(tabs@, db)[i] == db[b@.tables[i]].rows by {
                assert(tab_names(tabs@)[i] == tabs@[i].name@);
            }
        }
    }
    let (cols, rs) = run_query_exec(m, b, &tabs, Ghost(db))?;
    Ok(Out::Rows(cols, rs))
}

// ---- the entry points ----

/// Runs a statement that is already parsed (a prepared statement).
pub fn execute_stmt<M: OrderedMap>(m: &mut M, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
{
    hide(db_wf);
    hide(stores);
    hide(sem);
    proof {
        lemma_sem_txn(vals(params@), db);
    }
    match q {
        Stmt::Create { name, cols, pk } => exec_create(m, name, cols, pk, Ghost(vals(params@)), Ghost(db)),
        Stmt::Drop { name } => exec_drop(m, name, Ghost(vals(params@)), Ghost(db)),
        Stmt::Insert { table, cols, rows } => exec_insert(m, table, cols, rows, params, Ghost(db)),
        Stmt::Select(s) => exec_select(m, s, params, Ghost(db)),
        Stmt::Update { table, sets, wher } => exec_update(m, table, sets, wher, params, Ghost(db)),
        Stmt::Delete { table, wher } => exec_delete(m, table, wher, params, Ghost(db)),
        Stmt::Begin | Stmt::Commit | Stmt::Rollback => Err(DbErr::Sql(SqlErr::TxnControl)),
    }
}

/// Runs the text of a statement.
pub fn execute<M: OrderedMap>(m: &mut M, sql: &[u8], params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        ran(*old(m), *final(m), db, sem_text(sql@, vals(params@), db), r),
{
    match parse(sql) {
        None => Err(DbErr::Sql(SqlErr::Syntax)),
        Some(q) => {
            assert(is_text(sql@, q@));
            execute_stmt(m, &q, params, Ghost(db))
        },
    }
}

} // verus!
