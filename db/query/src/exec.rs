//! `execute`: a statement run on an `OrderedMap`, proved to return exactly what `sem::sem` says and to leave the map holding
//! exactly the database that `sem::sem` says.
//!
//! No `?` here: for each one the solver goes round in the conversions of errors (`From`), and that was most of its work.
use crate::alter::*;
use crate::ast::*;
use crate::bind::*;
#[cfg(verus_only)]
use crate::cases::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::dml::*;
#[cfg(verus_only)]
use crate::entries::*;
use crate::eval::*;
use crate::index::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::join::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::parse_stmt::*;
use crate::query::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
use crate::uniq::*;
use crate::val::*;
use crate::values::*;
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

/// The rows of an answer: they stay in memory.
pub open spec fn out_len(o: SOut) -> nat {
    match o {
        SOut::Rows(_, r) => r.len(),
        _ => 0,
    }
}

/// The run spent no more than `c`, and left nothing in memory but its answer.
pub open spec fn paid<E>(b0: Work, b1: Work, c: Cost, r: Result<Out, DbErr<E>>) -> bool {
    spent(b0, b1, c, if r is Ok { out_len(r->Ok_0@) } else { 0 }, !(r matches Err(DbErr::Store(_))))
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

proof fn lemma_make_base(cols: Seq<SColDef>, pks: Seq<Seq<Name>>)
    ensures
        make_base(cols, pks) matches Ok(sc) ==> schema_wf(sc),
{
    if let Ok(sc) = make_base(cols, pks) {
        let pc = plain_cols(cols, defaults(cols)->Ok_0);
        let scope = scope_of(Seq::empty(), pc);
        let ns = if pks.len() > 0 {
            pks[0]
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

proof fn lemma_add_uniqs(sc: SSchema, us: Seq<Seq<Name>>)
    requires
        schema_wf(sc),
    ensures
        add_uniqs(sc, us) matches Ok(s) ==> schema_wf(s),
    decreases us.len(),
{
    hide(make_index);
    hide(uniq_name);
    if us.len() > 0 {
        lemma_add_uniqs(sc, us.drop_last());
        if let Ok(s) = add_uniqs(sc, us.drop_last()) {
            lemma_make_index(s, Seq::empty(), uniq_name(us.len()), us.last(), true);
        }
    }
}

pub proof fn lemma_make_schema(cols: Seq<SColDef>, cons: Seq<STabCon>)
    ensures
        make_schema(cols, cons) matches Ok(sc) ==> schema_wf(sc),
{
    hide(make_base);
    hide(add_uniqs);
    hide(schema_wf);
    lemma_make_base(cols, tab_pks(cons));
    if let Ok(sc) = make_base(cols, tab_pks(cons)) {
        lemma_add_uniqs(sc, col_uniqs(cols) + tab_uniqs(cons));
    }
}

/// A new index keeps the table's schema well formed.
proof fn lemma_make_index(sc: SSchema, table: Name, name: Name, cols: Seq<Name>, uniq: bool)
    requires
        schema_wf(sc),
    ensures
        make_index(sc, table, name, cols, uniq) matches Ok(x) ==> {
            &&& x.uniq == uniq
            &&& idx_wf(sc.idx.push(x), sc.cols.len())
            &&& forall|k: int| 0 <= k < x.cols.len() ==> #[trigger] x.cols[k] < sc.cols.len()
        },
{
    let scope = scope_of(table, sc.cols);
    let n = sc.cols.len();
    lemma_bind_cols_ok(scope, cols);
    lemma_ix_pos(sc.idx, name);
    if let Ok(x) = make_index(sc, table, name, cols, uniq) {
        lemma_no_more_than(x.cols, n);
        let t = sc.idx.push(x);
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).name != (#[trigger] t[j]).name by {
            assert(t[i] == sc.idx[i]);
            if j < sc.idx.len() {
                assert(t[j] == sc.idx[j]);
            }
        }
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).name.len() <= MAX_NAME by {
            if i < sc.idx.len() {
                assert(t[i] == sc.idx[i]);
            }
        }
        assert forall|i: int| 0 <= i < t.len() implies 0 < (#[trigger] t[i]).cols.len() <= n by {
            if i < sc.idx.len() {
                assert(t[i] == sc.idx[i]);
            }
        }
        assert forall|i: int, k: int| 0 <= i < t.len() && 0 <= k < t[i].cols.len() implies #[trigger] t[i].cols[k] < n by {
            if i < sc.idx.len() {
                assert(t[i] == sc.idx[i]);
                assert(sc.idx[i].cols[k] < n);
            }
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

#[verifier::spinoff_prover]
fn exec_create<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, cols: &Vec<ColDef>, cons: &Vec<TabCon>, Ghost(args): Ghost<SArgs>, Ghost(
    db,
): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Create { name: name@, cols: defsv(cols@), cons: consv(cons@) }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Create { name: name@, cols: defsv(cols@), cons: consv(cons@) }, args, db), r),
{
    hide(sem_one);
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(make_schema);
    proof {
        lemma_cost_ddl(name@, name@, defsv(cols@), consv(cons@), Seq::empty(), false, args, db);
        lemma_sem_create(name@, defsv(cols@), consv(cons@), args, db);
    }
    match load_schema(m, name, Ghost(db)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(Some(_)) => return Err(DbErr::Sql(SqlErr::TableExists)),
        Ok(None) => {},
    }
    if name.len() > MAX_NAME {
        return Err(DbErr::Sql(SqlErr::TooMany));
    }
    proof {
        lemma_make_schema(defsv(cols@), consv(cons@));
    }
    match make_schema_exec(cols, cons) {
        Err(e) => Err(DbErr::Sql(e)),
        Ok(sc) => match create_table(m, name, &sc, Ghost(db)) {
            Err(e) => Err(DbErr::Store(e)),
            Ok(_) => Ok(Out::Done),
        },
    }
}

proof fn lemma_rows_len(rs: Seq<Seq<SRExpr>>)
    ensures
        eval_rows(rs) matches Ok(v) ==> v.len() == rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_rows_len(rs.drop_last());
    }
}

proof fn lemma_bind_rows_len(rs: Seq<Seq<SExpr>>, cols: Seq<usize>, tc: Seq<SCol>, cx: Cx)
    ensures
        bind_rows(rs, cols, tc, cx) matches Ok(v) ==> v.len() == rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_bind_rows_len(rs.drop_last(), cols, tc, cx);
    }
}

/// As many rows as VALUES lists.
proof fn lemma_plan_len(t: STable, n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs)
    ensures
        plan_insert(t, n, cols, rws, args) matches Ok(new) ==> new.len() == rws.len(),
{
    let tc = t.schema.cols;
    let cs = if cols.len() == 0 {
        Ok(all_cols(tc.len()))
    } else {
        bind_cols(scope_of(n, tc), cols)
    };
    if let Ok(cs) = cs {
        let cx = Cx { scope: Seq::empty(), args, group: None };
        lemma_bind_rows_len(rws, cs, tc, cx);
        if let Ok(rs) = bind_rows(rws, cs, tc, cx) {
            lemma_rows_len(rs.map_values(|es: Seq<SRExpr>| place(cs, es, tc.len(), |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(tc[j].default))));
        }
    }
}

/// The schema of a table that must exist.
fn need_schema<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<Schema, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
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

#[verifier::spinoff_prover]
fn exec_drop<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, Ghost(args): Ghost<SArgs>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Drop { name: name@ }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Drop { name: name@ }, args, db), r),
{
    hide(sem_one);
    hide(db_wf);
    hide(stores);
    proof {
        lemma_cost_ddl(name@, name@, Seq::empty(), Seq::empty(), Seq::empty(), false, args, db);
        lemma_sem_drop(name@, args, db);
    }
    let sc = match need_schema(m, name, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    match drop_rows(m, name, &sc, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => Ok(Out::Done),
    }
}

#[verifier::spinoff_prover]
fn exec_create_index<M: OrderedMap>(
    m: &mut Meter<M>,
    name: &Vec<u8>,
    table: &Vec<u8>,
    cols: &Vec<Vec<u8>>,
    uniq: bool,
    Ghost(args): Ghost<SArgs>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::CreateIndex { name: name@, table: table@, cols: names(cols@), uniq }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::CreateIndex { name: name@, table: table@, cols: names(cols@), uniq }, args, db), r),
{
    hide(sem_one);
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(idx_wf);
    proof {
        lemma_cost_ddl(name@, table@, Seq::empty(), Seq::empty(), names(cols@), uniq, args, db);
        lemma_sem_create_index(name@, table@, names(cols@), uniq, args, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    match make_index_exec(&sc, table, name, cols, uniq) {
        Err(e) => Err(DbErr::Sql(e)),
        Ok(x) => {
            proof {
                assert(sc@.cols.len() == sc.cols@.len());
                lemma_make_index(sc@, table@, name@, names(cols@), uniq);
                assert(sc@.idx.push(x@)[sc@.idx.len() as int] == x@);
            }
            if uniq {
                let hd = head_exec(true, table);
                match uniq_rows_exec(m, &hd, &x, Ghost(sc@), Ghost(table@), Ghost(db)) {
                    Err(e) => return Err(DbErr::Store(e)),
                    Ok(false) => return Err(DbErr::Sql(SqlErr::Unique)),
                    Ok(true) => {},
                }
            } else {
                assert(uniq_rows(x@, db[table@].rows)) by {
                    reveal(uniq_rows);
                }
            }
            match add_index(m, table, sc, x, Ghost(db)) {
                Err(e) => Err(DbErr::Store(e)),
                Ok(_) => Ok(Out::Done),
            }
        },
    }
}

#[verifier::spinoff_prover]
fn exec_drop_index<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, table: &Vec<u8>, Ghost(args): Ghost<SArgs>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::DropIndex { name: name@, table: table@ }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::DropIndex { name: name@, table: table@ }, args, db), r),
{
    hide(sem_one);
    hide(stores);
    hide(db_wf);
    hide(schema_wf);
    proof {
        lemma_cost_ddl(name@, table@, Seq::empty(), Seq::empty(), Seq::empty(), false, args, db);
        lemma_sem_drop_index(name@, table@, args, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let i = ix_pos_exec(&sc.idx, name);
    if i >= sc.idx.len() {
        return Err(DbErr::Sql(SqlErr::NoSuchIndex));
    }
    match remove_index(m, table, sc, i, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => Ok(Out::Done),
    }
}

#[verifier::spinoff_prover]
fn exec_alter<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, Ghost(word): Ghost<bool>, col: &ColDef, Ghost(args): Ghost<SArgs>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::AddColumn { table: table@, word, col: col@ }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::AddColumn { table: table@, word, col: col@ }, args, db), r),
{
    hide(sem_one);
    hide(stores);
    hide(db_wf);
    hide(schema_wf);
    hide(new_col);
    hide(more_cols);
    proof {
        lemma_cost_alter(table@, word, col@, args, db);
        lemma_sem_alter(table@, word, col@, args, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let c = match new_col_exec(&sc.cols, col) {
        Ok(c) => c,
        Err(e) => return Err(DbErr::Sql(e)),
    };
    match add_column(m, table, sc, c, Ghost(col@), Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(false) => Err(DbErr::Sql(SqlErr::NotNull)),
        Ok(true) => Ok(Out::Done),
    }
}

#[verifier::spinoff_prover]
fn exec_insert<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    cols: &Vec<Vec<u8>>,
    rws: &Vec<Vec<PExpr>>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            sem_one(SStmt::Insert { table: table@, cols: names(cols@), rows: rowsv(rws@) }, args@, db),
            r,
        ),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Insert { table: table@, cols: names(cols@), rows: rowsv(rws@) }, args@, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem_one);
    hide(plan_insert);
    hide(insert_all);
    proof {
        lemma_cost_insert(table@, names(cols@), rowsv(rws@), args@, db);
        lemma_sem_insert(table@, names(cols@), rowsv(rws@), args@, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let Tracked(mut places) = m.take(Ghost(rws@.len()));
    let new = plan_insert_exec(&sc, table, cols, rws, args, Ghost(db[table@]), Tracked(&mut places));
    m.give(Tracked(places));
    let new = match new {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(v) => v,
    };
    let hd = head_exec(true, table);
    proof {
        lemma_plan_len(db[table@], table@, names(cols@), rowsv(rws@), args@);
        lemma_at_table(*m, db, table@);
    }
    let ghost view0 = m.view();
    let r = insert_rows(m, &hd, &sc, new.all(), Ghost(table@), Ghost(db), Ghost(db[table@].rows));
    let count = new.len();
    if let Err(DbErr::Store(e)) = r {
        return Err(DbErr::Store(e));
    }
    m.give(new.free());
    match r {
        Ok(_) => Ok(Out::Count(count as u64)),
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
#[verifier::spinoff_prover]
fn replace_rows<M: OrderedMap>(
    m: &mut Meter<M>,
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
        spent(
            old(m).work(),
            final(m).work(),
            Cost {
                reads: new@.len() + 2 * (gone@.len() * sc@.idx.len()) + 3 * (new@.len() * sc@.idx.len()),
                writes: 2 * ((gone@.len() + new@.len()) * (1 + sc@.idx.len())),
                ..free_of_charge()
            },
            0,
            !(r matches Err(DbErr::Store(_))),
        ),
        final(m).base() == old(m).base(),
        // every search is for a clash of a new row, and ends with the entries that have its columns
        probed(old(m).asks(), final(m).asks(), n, sc@, sc@.idx.len() as int, rows(new@)),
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
    let ghost e = 1 + sc@.idx.len();
    assert((gone@.len() + new@.len()) * e == gone@.len() * e + new@.len() * e) by (nonlinear_arith);
    assert(gone@.len() * e >= 0 && new@.len() * e >= 0) by (nonlinear_arith);
    let ghost g = sc@.idx.len();
    assert(gone@.len() * g >= 0 && new@.len() * g >= 0) by (nonlinear_arith);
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

/// UPDATE once its names are bound.
#[verifier::spinoff_prover]
fn run_update<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: Schema, pred: XExpr, out: Vec<XExpr>, Ghost(b0): Ghost<Work>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db.dom().contains(table@),
        at_table(db, table@, sc@, head(true, table@)),
        out@.len() == sc@.cols.len(),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            match collect(SStage { pred: rv(pred), out: rvs(out@), cap: None }, db[table@].rows) {
                Err(e) => Err(e),
                Ok(new) => match insert_all(db[table@].schema, kept(rv(pred), db[table@].rows), new) {
                    Err(e) => Err(e),
                    Ok(rows) => Ok((with_rows(db, table@, rows), SOut::Count(new.len()))),
                },
            },
            r,
        ),
        paid(b0, final(m).work(), after(1, update_cost(db[table@], rv(pred), rvs(out@))), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(update_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(insert_all);
    hide(collect);
    hide(hits);
    hide(kept);
    let ghost n = table@;
    let ghost p = rv(pred);
    let ghost o = rvs(out@);
    let ghost b1 = m.work();
    let tabs = one_tab(head_exec(true, table), sc, Ghost(n), Ghost(db));
    let r = pick(m, &tabs, pred, out, Ghost(db));
    let ghost b2 = m.work();
    proof {
        if r is Err {
            lemma_pick_fails(b0, b1, b2, db[n], p, o, r->Err_0 is Sql);
        }
    }
    let (new, old) = match r {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let r = replace_rows(m, &tabs[0].head, &tabs[0].schema, old.all(), new.all(), Ghost(p), Ghost(n), Ghost(db));
    proof {
        lemma_update_bill(b0, b1, b2, m.work(), db[n], p, o, new@.len(), !(r matches Err(DbErr::Store(_))));
    }
    let count = new.len();
    match r {
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            m.give(old.free());
            m.give(new.free());
            return Err(DbErr::Sql(e));
        },
        Ok(_) => {},
    }
    m.give(old.free());
    m.give(new.free());
    Ok(Out::Count(count as u64))
}

#[verifier::spinoff_prover]
fn exec_update<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sets: &Vec<SetItem>,
    wher: &Option<PExpr>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            sem_one(SStmt::Update { table: table@, sets: setsv(sets@), wher: oev(*wher) }, args@, db),
            r,
        ),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Update { table: table@, sets: setsv(sets@), wher: oev(*wher) }, args@, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem_one);
    hide(insert_all);
    hide(collect);
    hide(kept);
    hide(bind_update);
    hide(update_cost);
    hide(with_rows);
    let ghost n = table@;
    let ghost b0 = m.work();
    proof {
        lemma_cost_update(n, setsv(sets@), oev(*wher), args@, db);
        lemma_sem_update(n, setsv(sets@), oev(*wher), args@, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let (pred, out) = match bind_update_exec(&sc, table, sets, wher, args, Ghost(db[n])) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    run_update(m, table, sc, pred, out, Ghost(b0), Ghost(db))
}

/// Takes out the rows `gone`, which `pred` picked.
#[verifier::spinoff_prover]
fn remove_rows<M: OrderedMap>(
    m: &mut Meter<M>,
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
        spent(old(m).work(), final(m).work(), move_cost(sc@, gone@.len()), 0, r is Ok),
        final(m).base() == old(m).base(),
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

/// DELETE once its condition is bound. `b0`: before the schema was read.
#[verifier::spinoff_prover]
fn run_delete<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: Schema, pred: XExpr, Ghost(b0): Ghost<Work>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db.dom().contains(table@),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            match collect(SStage { pred: rv(pred), out: Seq::empty(), cap: None }, db[table@].rows) {
                Err(e) => Err(e),
                Ok(new) => Ok((with_rows(db, table@, kept(rv(pred), db[table@].rows)), SOut::Count(new.len()))),
            },
            r,
        ),
        paid(b0, final(m).work(), after(1, delete_cost(db[table@], rv(pred))), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(delete_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    hide(kept);
    let ghost n = table@;
    let ghost p = rv(pred);
    let ghost b1 = m.work();
    let tabs = one_tab(head_exec(true, table), sc, Ghost(n), Ghost(db));
    let none: Vec<XExpr> = Vec::new();
    assert(rvs(none@) =~= Seq::empty());
    let r = pick(m, &tabs, pred, none, Ghost(db));
    let ghost b2 = m.work();
    proof {
        if r is Err {
            lemma_pick_fails(b0, b1, b2, db[n], p, Seq::empty(), r->Err_0 is Sql);
        }
    }
    let (new, old) = match r {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let r = remove_rows(m, &tabs[0].head, &tabs[0].schema, old.all(), Ghost(p), Ghost(n), Ghost(db));
    proof {
        lemma_delete_bill(b0, b1, b2, m.work(), db[n], p, old@.len(), r is Ok);
    }
    match r {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => {
            let count = old.len();
            m.give(old.free());
            m.give(new.free());
            Ok(Out::Count(count as u64))
        },
    }
}

#[verifier::spinoff_prover]
fn exec_delete<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, wher: &Option<PExpr>, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Delete { table: table@, wher: oev(*wher) }, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Delete { table: table@, wher: oev(*wher) }, args@, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sem_one);
    hide(bind_cond);
    hide(collect);
    hide(kept);
    hide(delete_cost);
    hide(with_rows);
    let ghost n = table@;
    let ghost b0 = m.work();
    proof {
        lemma_cost_delete(n, oev(*wher), args@, db);
        lemma_sem_delete(n, oev(*wher), args@, db);
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, table, &sc.cols);
    assert(scopev(scope@) =~= scope_of(n, sc@.cols));
    let env = Env { scope: &scope, args, group: None };
    let pred = match bind_plain(wher, &env) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(p) => p,
    };
    run_delete(m, table, sc, pred, Ghost(b0), Ghost(db))
}

// ---- SELECT ----

pub open spec fn tab_names(tabs: Seq<Tab>) -> Seq<Name> {
    tabs.map_values(|t: Tab| t.name@)
}

/// `tabs` and `more` are the tables of FROM: those of its product, and one for each step.
pub open spec fn tabs_for(tabs: Seq<Tab>, more: Seq<Vec<Tab>>, f: SFrom, db: SDb) -> bool {
    &&& tabs_ok(tabs, db)
    &&& tab_names(tabs) == f.tables
    &&& more_ok(more, f.steps, db)
}

/// Adds one table of the FROM clause.
#[verifier::spinoff_prover]
fn exec_table<'a, M: OrderedMap>(
    m: &mut Meter<M>,
    f: From<'a>,
    tabs: &mut Vec<Tab>,
    more: &mut Vec<Vec<Tab>>,
    t: &TableRef,
    on: &Option<PExpr>,
    left: bool,
    args: Args<'a>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<From<'a>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_for(old(tabs)@, old(more)@, f@, db),
    ensures
        final(m).work() == (Work { reads: old(m).work().reads + 1, ..old(m).work() }),
        final(m).base() == old(m).base(),
        match r {
            Ok(g) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& tabs_for(final(tabs)@, final(more)@, g@, db)
                &&& add_table(f@, t@, oev(*on), left, args@, db) == Ok::<SFrom, SqlErr>(g@)
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && add_table(
                f@,
                t@,
                oev(*on),
                left,
                args@,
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
        lemma_no_table(f@, t@, oev(*on), left, args@, db);
    }
    let sc = match need_schema(m, &t.table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost f0 = f;
    let g = match add_table_exec(f, t, on, left, args, &sc, Ghost(db)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(g) => g,
    };
    let ghost prev = tabs@;
    let ghost before = more@;
    let tab = Tab { name: Ghost(t.table@), head: head_exec(true, &t.table), schema: sc };
    if g.steps.len() > more.len() {
        let mut one: Vec<Tab> = Vec::new();
        one.push(tab);
        more.push(one);
        proof {
            let (a, b) = (stepsv(f0.steps@), stepsv(g.steps@));
            assert forall|i: int| 0 <= i < more@.len() implies tabs_ok((#[trigger] more@[i])@, db) && more@[i]@.len() == 1
                && more@[i]@[0].name@ == b[i].table by {
                if i < before.len() {
                    assert(more@[i] == before[i]);
                    assert(g.steps@.drop_last()[i] == g.steps@[i]);
                    assert(a[i] == b[i]);
                }
            }
        }
    } else {
        tabs.push(tab);
        assert(tab_names(tabs@) =~= tab_names(prev).push(t.table@));
    }
    Ok(g)
}

pub open spec fn joinsv(s: Seq<JoinItem>) -> Seq<SJoinItem> {
    s.map_values(|x: JoinItem| x@)
}

proof fn lemma_from(q: SSelect, args: SArgs, db: SDb)
    ensures
        bind_from(q, args, db) == match q.from {
            None => Ok(from0()),
            Some(t) => match add_table(from0(), t, None, false, args, db) {
                Err(e) => Err(e),
                Ok(f) => add_joins(f, q.joins, args, db),
            },
        },
{
}

/// `sem::bind_from`, and the tables to scan.
#[verifier::spinoff_prover]
fn exec_from<'a, M: OrderedMap>(m: &mut Meter<M>, q: &Select, args: Args<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (From<'a>, Vec<Tab>, Vec<Vec<Tab>>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: from_len(q@), ..free_of_charge() }, 0, true),
        final(m).base() == old(m).base(),
        match r {
            Ok((f, tabs, more)) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& tabs_for(tabs@, more@, f@, db)
                &&& bind_from(q@, args@, db) == Ok::<SFrom, SqlErr>(f@)
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && bind_from(q@, args@, db)
                == Err::<SFrom, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(add_table);
    hide(bind_from);
    proof {
        lemma_from(q@, args@, db);
    }
    let mut tabs: Vec<Tab> = Vec::new();
    let mut f = from0_exec();
    let mut more: Vec<Vec<Tab>> = Vec::new();
    assert(tab_names(tabs@) =~= Seq::empty());
    let first = match &q.from {
        None => return Ok((f, tabs, more)),
        Some(t) => t,
    };
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    let none: Option<PExpr> = None;
    f = match exec_table(m, f, &mut tabs, &mut more, first, &none, false, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost js = joinsv(q.joins@);
    let ghost p = args@;
    let ghost want = bind_from(q@, p, db);
    let mut i = 0;
    assert(js.skip(0) =~= js);
    while i < q.joins.len()
        invariant
            ready(*m, db),
            b0 == old(m).work(),
            m.work() == (Work { reads: (b0.reads + 1 + i) as nat, ..b0 }),
            from_len(q@) == 1 + q.joins@.len(),
            m.base() == old(m).base(),
            m.view() == view0,
            i <= q.joins@.len(),
            js == joinsv(q.joins@),
            p == args@,
            tabs_for(tabs@, more@, f@, db),
            want == bind_from(q@, p, db),
            want == add_joins(f@, js.skip(i as int), p, db),
            view0 == old(m).view(),
        decreases q.joins@.len() - i,
    {
        let j = &q.joins[i];
        assert(js.skip(i as int)[0] == j@);
        assert(js.skip(i as int).skip(1) =~= js.skip(i + 1));
        let left = matches!(j.kind, JoinKind::Left | JoinKind::LeftOuter);
        f = match exec_table(m, f, &mut tabs, &mut more, &j.t, &j.on, left, args, Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        i += 1;
    }
    Ok((f, tabs, more))
}

/// The tables of FROM are those that the query reads.
proof fn lemma_query_tabs(tabs: Seq<Tab>, more: Seq<Vec<Tab>>, f: SFrom, q: SQuery, db: SDb)
    requires
        tabs_for(tabs, more, f, db),
        q.tables == f.tables,
        same_steps(q.steps, f.steps),
    ensures
        tabs_ok(tabs, db),
        tab_tables(tabs, db) == tables_of(q.tables, db),
        more_ok(more, q.steps, db),
{
    assert forall|i: int| 0 <= i < tabs.len() implies tab_tables(tabs, db)[i] == db[q.tables[i]] by {
        assert(tab_names(tabs)[i] == tabs[i].name@);
    }
    assert(tab_tables(tabs, db) =~= tables_of(q.tables, db));
}

/// SELECT once it is bound. `b0`: before the `n` schemas were read.
#[verifier::spinoff_prover]
fn run_select<M: OrderedMap>(m: &mut Meter<M>, b: Query, tabs: &Vec<Tab>, more: &Vec<Vec<Tab>>, Ghost(b0): Ghost<Work>, Ghost(n): Ghost<nat>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == tables_of(b@.tables, db),
        more_ok(more@, b@.steps, db),
        b.desc@.len() <= b.out@.len(),
        spent(b0, old(m).work(), Cost { reads: n, ..free_of_charge() }, 0, true),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            match run_query(b@, db) {
                Err(e) => Err(e),
                Ok(rs) => Ok((db, SOut::Rows(b@.names, rs))),
            },
            r,
        ),
        paid(b0, final(m).work(), after(n, query_cost(b@, db)), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(run_query);
    hide(query_cost);
    hide(tabs_ok);
    hide(more_ok);
    let ghost b1 = m.work();
    let ghost sq = b@;
    let r = run_query_exec(m, b, tabs, more, Ghost(db));
    proof {
        let kept = if r is Ok { r->Ok_0.1@.len() } else { 0 };
        lemma_after(b0, b1, m.work(), n, query_cost(sq, db), kept, !(r matches Err(DbErr::Store(_))));
    }
    let (cols, rs) = match r {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    Ok(Out::Rows(cols, rs.hand_over()))
}

/// Reads the schemas of FROM and binds the query (`sem::bind_select`).
#[verifier::spinoff_prover]
fn exec_bind<'a, M: OrderedMap>(m: &mut Meter<M>, q: &Select, args: Args<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Query<'a>, Vec<Tab>, Vec<Vec<Tab>>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: from_len(q@), ..free_of_charge() }, 0, true),
        final(m).base() == old(m).base(),
        match r {
            Ok((b, tabs, more)) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& bind_select(q@, args@, db) == Ok::<SQuery, SqlErr>(b@)
                &&& tabs_ok(tabs@, db)
                &&& tab_tables(tabs@, db) == tables_of(b@.tables, db)
                &&& more_ok(more@, b@.steps, db)
                &&& b.desc@.len() <= b.out@.len()
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && bind_select(q@, args@, db) == Err::<
                SQuery,
                SqlErr,
            >(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(db_wf);
    hide(bind_from);
    hide(stores);
    hide(bind_select);
    hide(from_len);
    hide(tabs_for);
    hide(tabs_ok);
    hide(more_ok);
    hide(same_steps);
    proof {
        lemma_bind_from_err(q@, args@, db);
    }
    let (f, tabs, more) = match exec_from(m, q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost f0 = f@;
    let b = match bind_select_exec(q, f, args, Ghost(db)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(b) => b,
    };
    proof {
        lemma_query_tabs(tabs@, more@, f0, b@, db);
    }
    Ok((b, tabs, more))
}

#[verifier::spinoff_prover]
fn exec_select<M: OrderedMap>(m: &mut Meter<M>, q: &Select, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Select(q@), args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Select(q@), args@, db), r),
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(run_query);
    hide(bind_select);
    hide(sem_one);
    hide(query_cost);
    hide(from_len);
    hide(tabs_ok);
    hide(more_ok);
    let ghost b0 = m.work();
    proof {
        lemma_cost_select(q@, args@, db);
        lemma_sem_select(q@, args@, db);
    }
    let (b, tabs, more) = match exec_bind(m, q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    run_select(m, b, &tabs, &more, Ghost(b0), Ghost(from_len(q@)), Ghost(db))
}

// ---- the database stays well formed ----

proof fn lemma_eval_rows_len(rs: Seq<Seq<SRExpr>>, n: nat)
    requires
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == n,
    ensures
        eval_rows(rs) matches Ok(v) ==> forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).len() == n,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert(rs.last() == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n by {
            assert(d[i] == rs[i]);
        }
        lemma_eval_rows_len(d, n);
        crate::stage::lemma_eval_all_len(rs.last(), Seq::empty());
    }
}

proof fn lemma_steps_width(q: SStage, acc: Acc, s: Seq<SRow>)
    requires
        acc matches Ok(v) ==> forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).len() == q.out.len(),
    ensures
        steps(q, acc, s) matches Ok(v) ==> forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).len() == q.out.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        crate::stage::lemma_eval_all_len(q.out, s[0]);
        lemma_steps_width(q, step(q, acc, s[0]), s.skip(1));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sem_update_wf(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::Update { table, sets, wher }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(table_wf);
    hide(db_wf);
    hide(insert_all);
    lemma_wf_at(db);
    lemma_sem_update(table, sets, wher, args, db);
    if db.dom().contains(table) {
        let t = db[table];
        if let Ok((pred, out)) = bind_update(t, table, sets, wher, args) {
            assert(out.len() == t.schema.cols.len());
            let st = SStage { pred, out, cap: None };
            lemma_steps_width(st, Ok(Seq::empty()), t.rows);
            lemma_split(t.schema, t.rows, pred);
            if let Ok(new) = collect(st, t.rows) {
                lemma_insert_all_wf(t.schema, kept(pred, t.rows), new);
                if let Ok(rs) = insert_all(t.schema, kept(pred, t.rows), new) {
                    lemma_db_insert(db, table, tbl(t.schema, rs));
                }
            }
        }
    }
}

/// Whatever a statement does, the database after it is well formed: every row has its table's columns, of their types, NULL
/// only where allowed, and rows are in strict primary-key order, so that no two rows have the same key.
pub proof fn lemma_sem_wf(q: SStmt, params: Seq<SVal>, db: SDb)
    requires
        db_wf(db),
    ensures
        sem(q, params, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(subs_sem);
    hide(db_wf);
    if let SStmt::With { subs, main } = q {
        if let Ok(v) = subs_sem(subs, params, db) {
            lemma_sem_one_wf(*main, SArgs { params, subs: v }, db);
        }
    } else {
        lemma_sem_one_wf(q, no_subs(params), db);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sem_one_wf(q: SStmt, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(q, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(table_wf);
    hide(db_wf);
    hide(schema_wf);
    hide(idx_wf);
    hide(make_schema);
    hide(make_index);
    hide(new_col);
    hide(more_cols);
    hide(insert_all);
    hide(bind_update);
    hide(plan_insert);
    hide(collect);
    lemma_wf_at(db);
    match q {
        SStmt::Create { name, cols, cons } => {
            lemma_sem_create(name, cols, cons, args, db);
            lemma_make_schema(cols, cons);
            if name.len() > MAX_NAME {
            } else if let Ok(schema) = make_schema(cols, cons) {
                let t = STable { schema, rows: Seq::empty() };
                assert(table_wf(t)) by {
                    reveal(table_wf);
                }
                lemma_db_insert(db, name, t);
            }
        },
        SStmt::Drop { name } => {
            lemma_sem_drop(name, args, db);
        },
        SStmt::CreateIndex { name, table, cols, uniq } => {
            lemma_sem_create_index(name, table, cols, uniq, args, db);
            if db.dom().contains(table) {
                let sc = db[table].schema;
                assert(table_wf(db[table]));
                assert(schema_wf(sc)) by {
                    reveal(table_wf);
                }
                lemma_make_index(sc, table, name, cols, uniq);
                if let Ok(x) = make_index(sc, table, name, cols, uniq) {
                    if uniq_rows(x, db[table].rows) {
                        assert(all_uniq(sc.idx, db[table].rows)) by {
                            reveal(table_wf);
                        }
                        lemma_push_uniq(sc.idx, x, db[table].rows);
                        lemma_idx_table(db, table, sc.idx.push(x));
                    }
                }
            }
        },
        SStmt::AddColumn { table, word, col } => {
            lemma_sem_alter(table, word, col, args, db);
            if db.dom().contains(table) {
                if let Ok(c) = new_col(db[table].schema.cols, col) {
                    if can_fill(db[table], c) {
                        lemma_more_cols(db[table], col, c);
                        lemma_db_insert(db, table, more_cols(db[table], c));
                    }
                }
            }
        },
        SStmt::DropIndex { name, table } => {
            lemma_sem_drop_index(name, table, args, db);
            if db.dom().contains(table) {
                let sc = db[table].schema;
                let i = ix_pos(sc.idx, name);
                assert(table_wf(db[table]));
                assert(schema_wf(sc)) by {
                    reveal(table_wf);
                }
                lemma_ix_pos(sc.idx, name);
                assert(idx_wf(sc.idx, sc.cols.len())) by {
                    reveal(schema_wf);
                }
                if i < sc.idx.len() {
                    lemma_remove_idx(sc.idx, i, sc.cols.len());
                    assert(all_uniq(sc.idx, db[table].rows)) by {
                        reveal(table_wf);
                    }
                    lemma_remove_uniq(sc.idx, i, db[table].rows);
                    lemma_idx_table(db, table, sc.idx.remove(i));
                }
            }
        },
        SStmt::Insert { table, cols, rows } => {
            lemma_sem_insert(table, cols, rows, args, db);
            if db.dom().contains(table) {
                let t = db[table];
                lemma_plan_width(t, table, cols, rows, args);
                if let Ok(new) = plan_insert(t, table, cols, rows, args) {
                    lemma_insert_all_wf(t.schema, t.rows, new);
                    if let Ok(rs) = insert_all(t.schema, t.rows, new) {
                        lemma_db_insert(db, table, tbl(t.schema, rs));
                    }
                }
            }
        },
        SStmt::Select(s) => {
            lemma_sem_select(s, args, db);
        },
        SStmt::Update { table, sets, wher } => {
            lemma_sem_update_wf(table, sets, wher, args, db);
        },
        SStmt::Delete { table, wher } => {
            lemma_sem_delete(table, wher, args, db);
            if db.dom().contains(table) {
                let t = db[table];
                let cx = Cx { scope: scope_of(table, t.schema.cols), args, group: None };
                if let Ok(w) = bind_cond(wher, cx, Seq::empty()) {
                    lemma_split(t.schema, t.rows, w.e);
                    lemma_db_insert(db, table, tbl(t.schema, kept(w.e, t.rows)));
                }
            }
        },
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => {
            lemma_sem_txn(args, db);
        },
        SStmt::With { .. } => {
            reveal(sem_one);
        },
    }
}

proof fn lemma_wf_at(db: SDb)
    requires
        db_wf(db),
    ensures
        forall|n: Name| #[trigger] db.dom().contains(n) ==> table_wf(db[n]) && n.len() <= MAX_NAME,
        forall|n: Name| db_wf(#[trigger] db.remove(n)),
{
    hide(table_wf);
    assert forall|n: Name| db_wf(#[trigger] db.remove(n)) by {
        assert forall|x: Name| #[trigger] db.remove(n).dom().contains(x) implies table_wf(db.remove(n)[x]) && x.len() <= MAX_NAME by {
            assert(db.dom().contains(x));
        }
    }
}

proof fn lemma_idx_table(db: SDb, n: Name, idx: Seq<SIndex>)
    requires
        db_wf(db),
        db.dom().contains(n),
        idx_wf(idx, db[n].schema.cols.len()),
        all_uniq(idx, db[n].rows),
    ensures
        db_wf(with_idx(db, n, idx)),
{
    assert(table_wf(db[n]));
    lemma_table_idx(db, n, idx);
    lemma_db_insert(db, n, with_idx(db, n, idx)[n]);
}

proof fn lemma_db_insert(db: SDb, n: Name, t: STable)
    requires
        db_wf(db),
        table_wf(t),
        n.len() <= MAX_NAME,
    ensures
        db_wf(db.insert(n, t)),
{
    hide(table_wf);
    assert forall|x: Name| #[trigger] db.insert(n, t).dom().contains(x) implies table_wf(db.insert(n, t)[x]) && x.len() <= MAX_NAME by {
        if x != n {
            assert(db.dom().contains(x));
        }
    }
}

proof fn lemma_plan_width(t: STable, n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs)
    ensures
        plan_insert(t, n, cols, rws, args) matches Ok(new) ==> forall|i: int|
            0 <= i < new.len() ==> (#[trigger] new[i]).len() == t.schema.cols.len(),
{
    let tc = t.schema.cols;
    let cs = if cols.len() == 0 {
        Ok(all_cols(tc.len()))
    } else {
        bind_cols(scope_of(n, tc), cols)
    };
    if let Ok(cs) = cs {
        if let Ok(rs) = bind_rows(rws, cs, tc, Cx { scope: Seq::empty(), args, group: None }) {
            let full = rs.map_values(|es: Seq<SRExpr>| place(cs, es, tc.len(), |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(tc[j].default)));
            lemma_eval_rows_len(full, tc.len());
        }
    }
}

// ---- the entry points ----

/// Runs a subquery (`sem::sub_sem`). The second result is the places of its values.
#[verifier::spinoff_prover]
fn exec_sub<M: OrderedMap>(m: &mut Meter<M>, s: &SubQ, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<(Sub, Tracked<Room>), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            sub_cost(s@, args@, db),
            if r is Ok { r->Ok_0.0@.vals.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok((v, room)) => ready(*final(m), db) && final(m).view() == old(m).view() && sub_sem(s@, args@, db) == Ok::<SSub, SqlErr>(v@)
                && room@.n() == v@.vals.len(),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && sub_sem(s@, args@, db) == Err::<SSub, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(run_query);
    hide(bind_select);
    hide(query_cost);
    hide(from_len);
    hide(tabs_ok);
    hide(more_ok);
    let ghost b0 = m.work();
    let ghost n = from_len(s.q@);
    let (b, tabs, more) = match exec_bind(m, &s.q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost b1 = m.work();
    let ghost want = limited(b@, s.of);
    let width = b.tys.len();
    let ty = if b.tys.len() > 0 {
        b.tys[0]
    } else {
        None
    };
    let win = limited_exec(b.win, s.of);
    let b = Query { win, ..b };
    assert(b@ == want);
    let r = run_query_exec(m, b, &tabs, &more, Ghost(db));
    let ghost b2 = m.work();
    proof {
        let kept = if r is Ok { r->Ok_0.1@.len() } else { 0 };
        lemma_after(b0, b1, b2, n, query_cost(want, db), kept, !(r matches Err(DbErr::Store(_))));
    }
    let rs = match r {
        Ok(x) => x.1,
        Err(e) => return Err(e),
    };
    assert(sub_rows(want, db) == rs@.len()) by {
        assert(rows(rs@).len() == rs@.len());
    }
    let mut t = Tally::new();
    let (vals, room) = first_vals_exec(&mut t, rs);
    m.compared(Ghost(t.n()));
    Ok((Sub { width, ty, vals }, room))
}

/// Runs the subqueries of a statement in order (`sem::subs_sem`). The second result is the places of their values.
#[verifier::spinoff_prover]
fn exec_subs<M: OrderedMap>(m: &mut Meter<M>, subs: &Vec<SubQ>, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Sub>, Tracked<Room>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ({
            let (a, b, c) = (old(m).work(), final(m).work(), subs_cost(subqs(subs@), vals(params@), db));
            &&& a.reads <= b.reads <= a.reads + c.reads
            &&& a.writes <= b.writes <= a.writes + c.writes
            &&& a.cmps <= b.cmps <= a.cmps + c.cmps
            &&& r is Ok || r->Err_0 is Sql ==> {
                &&& b.held == a.held + if r is Ok { vals_held(subsv(r->Ok_0.0@)) } else { 0 }
                &&& a.peak <= b.peak <= most(a.peak, a.held + c.peak)
            }
        }),
        match r {
            Ok((v, room)) => ready(*final(m), db) && final(m).view() == old(m).view() && subs_sem(subqs(subs@), vals(params@), db) == Ok::<
                Seq<SSub>,
                SqlErr,
            >(subsv(v@)) && room@.n() == vals_held(subsv(v@)),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && subs_sem(subqs(subs@), vals(params@), db)
                == Err::<Seq<SSub>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(db_wf);
    hide(stores);
    hide(sub_sem);
    hide(sub_cost);
    let ghost w = subqs(subs@);
    let ghost ps = vals(params@);
    let ghost b0 = m.work();
    let mut out: Vec<Sub> = Vec::new();
    let tracked mut places = Room::none();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(subsv(out@) =~= Seq::empty());
    while i < subs.len()
        invariant
            i <= subs@.len(),
            w == subqs(subs@),
            ps == vals(params@),
            b0 == old(m).work(),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            subs_sem(w.take(i as int), ps, db) == Ok::<Seq<SSub>, SqlErr>(subsv(out@)),
            places.n() == vals_held(subsv(out@)),
            ({
                let (b, c) = (m.work(), subs_cost(w.take(i as int), ps, db));
                &&& b0.reads <= b.reads <= b0.reads + c.reads
                &&& b0.writes <= b.writes <= b0.writes + c.writes
                &&& b0.cmps <= b.cmps <= b0.cmps + c.cmps
                &&& b.held == b0.held + vals_held(subsv(out@))
                &&& b0.peak <= b.peak <= most(b0.peak, b0.held + c.peak)
            }),
        decreases subs@.len() - i,
    {
        let ghost now = w.take(i + 1);
        proof {
            assert(now.drop_last() =~= w.take(i as int));
            assert(now.last() == subs@[i as int]@);
        }
        let args = Args { params, subs: &out };
        assert(args@.subs == subsv(out@));
        let r = exec_sub(m, &subs[i], args, Ghost(db));
        match r {
            Err(e) => {
                proof {
                    lemma_subs_part(w, i + 1, ps, db);
                }
                if let DbErr::Sql(_) = e {
                    m.give(Tracked(places));
                }
                return Err(e);
            },
            Ok((v, room)) => {
                let Tracked(room) = room;
                let ghost before = subsv(out@);
                proof {
                    places.join(room);
                }
                out.push(v);
                proof {
                    assert(subsv(out@) =~= before.push(v@));
                    assert(before.push(v@).drop_last() =~= before);
                }
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok((out, Tracked(places)))
}

/// The first `i` subqueries cost no more than all, and those after one that fails are not run.
proof fn lemma_subs_part(w: Seq<SSubQ>, i: int, ps: Seq<SVal>, db: SDb)
    requires
        0 <= i <= w.len(),
    ensures
        subs_sem(w.take(i), ps, db) is Err ==> subs_sem(w, ps, db) == subs_sem(w.take(i), ps, db),
        ({
            let (c, d) = (subs_cost(w.take(i), ps, db), subs_cost(w, ps, db));
            c.reads <= d.reads && c.writes <= d.writes && c.cmps <= d.cmps && c.peak <= d.peak
        }),
    decreases w.len() - i,
{
    hide(sub_sem);
    hide(sub_cost);
    if i < w.len() {
        assert(w.take(i + 1).drop_last() =~= w.take(i));
        lemma_subs_part(w, i + 1, ps, db);
    } else {
        assert(w.take(i) =~= w);
    }
}

/// Runs a statement that is already parsed (a prepared statement), on a map that counts what it is asked for: the statement does
/// what it means, for no more than `cost::cost` says.
#[verifier::spinoff_prover]
pub fn execute_on<M: OrderedMap>(m: &mut Meter<M>, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
        paid(old(m).work(), final(m).work(), cost(q@, vals(params@), db), r),
{
    hide(db_wf);
    hide(stores);
    hide(sem_one);
    hide(subs_sem);
    hide(subs_cost);
    reveal(cost_with);
    match q {
        Stmt::With { subs, main } => {
            let ghost b0 = m.work();
            let (v, places) = match exec_subs(m, subs, params, Ghost(db)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let ghost b1 = m.work();
            let args = Args { params, subs: &v };
            assert(args@ == SArgs { params: vals(params@), subs: subsv(v@) });
            let r = execute_one(m, main, args, Ghost(db));
            if let Err(DbErr::Store(e)) = r {
                return Err(DbErr::Store(e));
            }
            m.give(places);
            r
        },
        _ => {
            let none: Vec<Sub> = Vec::new();
            let args = Args { params, subs: &none };
            assert(subsv(none@) =~= Seq::empty());
            assert(args@ == no_subs(vals(params@)));
            execute_one(m, q, args, Ghost(db))
        },
    }
}

proof fn lemma_with_alone(q: SStmt, args: SArgs, db: SDb)
    requires
        q is With,
    ensures
        sem_one(q, args, db) == Err::<(SDb, SOut), SqlErr>(SqlErr::Syntax),
        cost_one(q, args, db) == free_of_charge(),
{
    reveal(cost_one);
}

/// A statement whose subqueries have been run.
#[verifier::spinoff_prover]
fn execute_one<M: OrderedMap>(m: &mut Meter<M>, q: &Stmt, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(q@, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(q@, args@, db), r),
{
    hide(db_wf);
    hide(stores);
    hide(sem_one);
    proof {
        lemma_sem_txn(args@, db);
        lemma_cost_txn(args@, db);
    }
    match q {
        Stmt::Create { name, cols, cons } => exec_create(m, name, cols, cons, Ghost(args@), Ghost(db)),
        Stmt::Drop { name } => exec_drop(m, name, Ghost(args@), Ghost(db)),
        Stmt::CreateIndex { name, table, cols, uniq } => exec_create_index(m, name, table, cols, *uniq, Ghost(args@), Ghost(db)),
        Stmt::DropIndex { name, table } => exec_drop_index(m, name, table, Ghost(args@), Ghost(db)),
        Stmt::AddColumn { table, word: _, col } => exec_alter(m, table, Ghost(q@->word), col, Ghost(args@), Ghost(db)),
        Stmt::Insert { table, cols, rows } => exec_insert(m, table, cols, rows, args, Ghost(db)),
        Stmt::Select(s) => exec_select(m, s, args, Ghost(db)),
        Stmt::Update { table, sets, wher } => exec_update(m, table, sets, wher, args, Ghost(db)),
        Stmt::Delete { table, wher } => exec_delete(m, table, wher, args, Ghost(db)),
        Stmt::Begin | Stmt::Commit | Stmt::Rollback => Err(DbErr::Sql(SqlErr::TxnControl)),
        Stmt::With { .. } => {
            proof {
                lemma_with_alone(q@, args@, db);
            }
            Err(DbErr::Sql(SqlErr::Syntax))
        },
    }
}

/// The same on a plain map. The second result is what a `Meter` around `m` counted, from nothing: every call that reached `m` is in it.
#[verifier::spinoff_prover]
pub fn execute_stmt<M: OrderedMap>(m: &mut M, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: (
    Result<Out, DbErr<M::Error>>,
    Ghost<Work>,
))
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r.0),
        paid(no_work(), r.1@, cost(q@, vals(params@), db), r.0),
{
    hide(db_wf);
    hide(stores);
    hide(sem);
    hide(cost);
    let mut c = Meter::new(m);
    proof {
        c.lemma_map();
    }
    let r = execute_on(&mut c, q, params, Ghost(db));
    proof {
        c.lemma_map();
    }
    let w = c.finish();
    (r, w)
}

/// The cost of a text (`cost::cost`); one that is no statement costs nothing.
pub open spec fn cost_text(s: Seq<u8>, params: Seq<SVal>, db: SDb) -> Cost {
    if exists|q: SStmt| is_text(s, q) {
        cost(choose|q: SStmt| is_text(s, q), params, db)
    } else {
        free_of_charge()
    }
}

/// Runs the text of a statement on a map that counts.
#[verifier::spinoff_prover]
pub fn execute_text_on<M: OrderedMap>(m: &mut Meter<M>, sql: &[u8], params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_text(sql@, vals(params@), db), r),
        paid(old(m).work(), final(m).work(), cost_text(sql@, vals(params@), db), r),
{
    match parse(sql) {
        None => Err(DbErr::Sql(SqlErr::Syntax)),
        Some(q) => {
            assert(is_text(sql@, q@));
            execute_on(m, &q, params, Ghost(db))
        },
    }
}

/// Runs the text of a statement; the second result as in `execute_stmt`.
pub fn execute<M: OrderedMap>(m: &mut M, sql: &[u8], params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: (
    Result<Out, DbErr<M::Error>>,
    Ghost<Work>,
))
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_text(sql@, vals(params@), db), r.0),
        paid(no_work(), r.1@, cost_text(sql@, vals(params@), db), r.0),
{
    match parse(sql) {
        None => (Err(DbErr::Sql(SqlErr::Syntax)), Ghost(no_work())),
        Some(q) => {
            assert(is_text(sql@, q@));
            execute_stmt(m, &q, params, Ghost(db))
        },
    }
}

/// A map together with the database it holds, for callers that do not track that themselves.
pub struct Session<M: OrderedMap> {
    pub map: M,
    pub db: Ghost<SDb>,
    /// What the last statement took.
    pub bill: Ghost<Work>,
}

impl<M: OrderedMap> Session<M> {
    pub open spec fn ok(&self) -> bool {
        ready(self.map, self.db@)
    }

    /// A map without entries is the database without tables.
    pub fn empty(map: M) -> (r: Session<M>)
        requires
            map.inv(),
            !map.failed(),
            map.view() == Map::<Bytes, Bytes>::empty(),
        ensures
            r.ok(),
            r.db@ == Map::<Name, STable>::empty(),
            r.map == map,
    {
        proof {
            lemma_stores_empty();
        }
        Session { map, db: Ghost(Map::empty()), bill: Ghost(no_work()) }
    }

    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> (r: Result<Out, DbErr<M::Error>>)
        requires
            old(self).ok(),
        ensures
            final(self).map.base() == old(self).map.base(),
            ran(old(self).map, final(self).map, old(self).db@, sem_text(sql@, vals(params@), old(self).db@), r),
            paid(no_work(), final(self).bill@, cost_text(sql@, vals(params@), old(self).db@), r),
            !(r matches Err(DbErr::Store(_))) ==> final(self).ok(),
            r is Ok ==> final(self).db@ == sem_text(sql@, vals(params@), old(self).db@)->Ok_0.0,
            r is Err ==> final(self).db == old(self).db,
    {
        let ghost want = sem_text(sql@, vals(params@), self.db@);
        let (r, bill) = execute(&mut self.map, sql, params, Ghost(self.db@));
        self.bill = bill;
        if r.is_ok() {
            self.db = Ghost(want->Ok_0.0);
        }
        r
    }
}

} // verus!
