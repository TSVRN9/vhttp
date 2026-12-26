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
use crate::each::*;
#[cfg(verus_only)]
use crate::entries::*;
use crate::eval::*;
use crate::index::*;
use crate::inplace::*;
#[cfg(verus_only)]
use crate::layout::*;
#[cfg(verus_only)]
use crate::join::*;
use crate::map::*;
use crate::refs::*;
use crate::meter::*;
use crate::pile::*;
use crate::nest::*;
use crate::united::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::parse_stmt::*;
use crate::query::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::sort::*;
use crate::store::*;
use crate::sweep::settle_gone;
#[cfg(verus_only)]
use crate::toll::leave_cost;
use crate::uniq::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

/// The result of a statement.
#[derive(Debug)]
pub enum Out {
    /// CREATE and DROP.
    Done,
    /// INSERT, UPDATE and DELETE: how many rows.
    Count(u64),
    /// SELECT: the names of the columns, and the rows.
    Rows(Vec<Vec<u8>>, Vec<Row>),
    /// INSERT, UPDATE and DELETE with RETURNING: the same, of the rows that were changed.
    Returned(Vec<Vec<u8>>, Vec<Row>),
}

impl View for Out {
    type V = SOut;

    open spec fn view(&self) -> SOut {
        match *self {
            Out::Done => SOut::Done,
            Out::Count(n) => SOut::Count(n as nat),
            Out::Rows(n, r) => SOut::Rows(names(n@), rows(r@)),
            Out::Returned(n, r) => SOut::Returned(names(n@), rows(r@)),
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
        SOut::Rows(_, r) | SOut::Returned(_, r) => r.len(),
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

pub proof fn lemma_bind_cols_ok(sc: Scope, ns: Seq<Name>)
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

proof fn lemma_one_index_more(sc: SSchema, x: SIndex)
    requires
        schema_wf(sc),
        idx_wf(sc.idx.push(x), sc.cols.len()),
    ensures
        schema_wf(SSchema { idx: sc.idx.push(x), ..sc }),
{
    hide(idx_wf);
}

#[verifier::spinoff_prover]
proof fn lemma_add_uniqs(sc: SSchema, us: Seq<Seq<Name>>)
    requires
        schema_wf(sc),
    ensures
        add_uniqs(sc, us) matches Ok(s) ==> schema_wf(s),
    decreases us.len(),
{
    hide(schema_wf);
    hide(idx_wf);
    hide(make_index);
    hide(uniq_name);
    if us.len() > 0 {
        lemma_add_uniqs(sc, us.drop_last());
        if let Ok(s) = add_uniqs(sc, us.drop_last()) {
            lemma_make_index(s, Seq::empty(), uniq_name(us.len()), us.last(), true);
            if let Ok(x) = make_index(s, Seq::empty(), uniq_name(us.len()), us.last(), true) {
                lemma_one_index_more(s, x);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_make_schema(cols: Seq<SColDef>, cons: Seq<STabCon>)
    ensures
        make_schema(cols, cons) matches Ok(sc) ==> schema_wf(sc),
{
    hide(make_base);
    hide(add_uniqs);
    hide(add_checks);
    hide(schema_wf);
    lemma_make_base(cols, tab_pks(cons));
    if let Ok(sc) = make_base(cols, tab_pks(cons)) {
        lemma_add_uniqs(sc, col_uniqs(cols) + tab_uniqs(cons));
        if let Ok(s) = add_uniqs(sc, col_uniqs(cols) + tab_uniqs(cons)) {
            crate::checks::lemma_add_checks(s, col_checks(cols) + tab_checks(cons));
        }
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
        assert forall|i: int| 0 <= i < t.len() implies 0 < (#[trigger] t[i]).cols.len() <= MAX_COLS by {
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
pub proof fn lemma_at_table<M: OrderedMap>(m: M, db: SDb, n: Name)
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
proof fn lemma_held_wf<M: OrderedMap>(m: M, db: SDb)
    requires
        ready(m, db),
    ensures
        db_wf(db),
{
    reveal(stores);
}

/// What CREATE TABLE does once its columns are known.
#[verifier::spinoff_prover]
fn new_table<M: OrderedMap>(
    m: &mut Meter<M>,
    name: &Vec<u8>,
    sc: Schema,
    fks: &Vec<(Vec<&Vec<u8>>, &Fk)>,
    Ghost(db): Ghost<SDb>,
    Ghost(b0): Ghost<Work>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        !db.dom().contains(name@),
        name@.len() <= MAX_NAME,
        schema_wf(sc@),
        sc@.links.len() == 0,
        spent(b0, old(m).work(), Cost { reads: 1, ..free_of_charge() }, 0, true),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, match add_links(sc@, name@, crate::links::fksv(fks@), db) {
            Err(e) => Err(e),
            Ok(schema) => Ok((adopted(db.insert(name@, STable { schema, rows: Seq::empty() }), schema.links, name@), SOut::Done)),
        }, r),
        spent(b0, final(m).work(), create_cost(fks@.len()), 0, !(r matches Err(DbErr::Store(_)))),
{
    let ghost fs = crate::links::fksv(fks@);
    let ghost view0 = m.view();
    proof {
        assert(fs.len() == fks@.len());
        lemma_held_wf(*m, db);
        crate::stay::lemma_new_table(name@, sc@, fs, db);
        crate::stay::lemma_links_len(sc@, name@, fs, db);
    }
    let sc = match crate::adopt::add_links_exec(m, sc, name, fks, Ghost(db)) {
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            proof {
                lemma_stores_map(view0, m.view(), db);
            }
            return Err(DbErr::Sql(e));
        },
        Ok(sc) => sc,
    };
    let ghost d = db.insert(name@, STable { schema: sc@, rows: Seq::empty() });
    if let Err(e) = create_table(m, name, &sc, Ghost(db)) {
        return Err(DbErr::Store(e));
    }
    match crate::adopt::relate(m, &sc.links, name, true, Ghost(d)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(_) => Ok(Out::Done),
    }
}

/// What DROP TABLE does once it is known that no other table has a foreign key to this one.
#[verifier::spinoff_prover]
fn old_table<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, Ghost(db): Ghost<SDb>, Ghost(b0): Ghost<Work>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tied(db),
        at_table(db, name@, sc@, head(true, name@)),
        without(sc@.kids, name@).len() == 0,
        spent(b0, old(m).work(), Cost { reads: 1, ..free_of_charge() }, 0, true),
    ensures
        final(m).base() == old(m).base(),
        r is Err ==> broken(*final(m)),
        r is Ok ==> ready(*final(m), disowned(db, sc@.links, name@).remove(name@)),
        spent(b0, final(m).work(), after(1, then(relate_cost(sc@.links.len()), drop_cost(db[name@]))), 0, r is Ok),
{
    let ghost d = disowned(db, sc@.links, name@);
    proof {
        lemma_held_wf(*m, db);
        crate::ties::lemma_tied_drop(db, name@);
        crate::ties::lemma_but_kids(db, d);
        crate::ties::lemma_no_kids(db, name@);
        assert forall|k: int| 0 <= k < sc@.links.len() implies db.dom().contains((#[trigger] sc@.links[k]).table) by {
            reveal(tied);
            assert(link_at(db, name@, k));
        }
        assert(drop_cost(d[name@]) == drop_cost(db[name@])) by {
            reveal(drop_cost);
        }
    }
    crate::adopt::relate(m, &sc.links, name, false, Ghost(db))?;
    let Schema { cols, pk, idx, checks, links, kids: _ } = sc;
    let kids: Vec<Vec<u8>> = Vec::new();
    assert(names(kids@) =~= Seq::empty());
    let sc = Schema { cols, pk, idx, checks, links, kids };
    assert(sc@ == d[name@].schema);
    drop_rows(m, name, &sc, Ghost(d))
}

fn exec_create<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, cols: &Vec<ColDef>, cons: &Vec<TabCon>, Ghost(args): Ghost<SArgs>, Ghost(
    db,
): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Create { name: name@, cols: defsv(cols@), cons: consv(cons@) }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Create { name: name@, cols: defsv(cols@), cons: consv(cons@) }, args, db), r),
{
    hide(sem_one);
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
    let sc = match make_schema_exec(cols, cons) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(sc) => sc,
    };
    let fks = crate::links::fks_of(cols, cons);
    let ghost fs = crate::links::fksv(fks@);
    proof {
        assert(fs.len() == fks@.len());
        crate::stay::lemma_no_links(defsv(cols@), consv(cons@));
        lemma_held_wf(*m, db);
    }
    new_table(m, name, sc, &fks, Ghost(db), Ghost(old(m).work()))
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
pub proof fn lemma_plan_len(t: STable, n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs)
    ensures
        plan_insert(t, n, cols, rws, args) matches Ok(new) ==> new.len() == rws.len(),
{
    reveal(plan_insert);
    let tc = t.schema.cols;
    let cs = if cols.len() == 0 {
        Ok(all_cols(tc.len()))
    } else {
        bind_cols(scope_of(n, tc), cols)
    };
    if let Ok(cs) = cs {
        let cx = Cx { scope: Seq::empty(), args, group: None, cols: Seq::empty() };
        lemma_bind_rows_len(rws, cs, tc, cx);
        if let Ok(rs) = bind_rows(rws, cs, tc, cx) {
            lemma_rows_len(rs.map_values(|es: Seq<SRExpr>| place(cs, es, tc.len(), |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(tc[j].default))));
        }
    }
}

/// The schema of a table that must exist.
pub fn need_schema<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<Schema, DbErr<M::Error>>)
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
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Drop { name: name@ }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Drop { name: name@ }, args, db), r),
{
    hide(sem_one);
    proof {
        lemma_cost_ddl(name@, name@, Seq::empty(), Seq::empty(), Seq::empty(), false, args, db);
        lemma_sem_drop(name@, args, db);
    }
    let sc = match need_schema(m, name, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if crate::adopt::others(&sc.kids, name) {
        return Err(DbErr::Sql(SqlErr::ForeignKey));
    }
    match old_table(m, name, sc, Ghost(db), Ghost(old(m).work())) {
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
/// The new rows of an INSERT, once they are known, at a cost of `c` since `b0`: they are put in, and then each must have its parents.
#[verifier::spinoff_prover]
pub fn put_new<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: &Schema, new: Pile<Row>, Ghost(b0): Ghost<Work>, Ghost(c): Ghost<Cost>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        table_wf(db[table@]),
        wide(new@, sc@.cols.len()),
        spent(b0, old(m).work(), after(1, c), new@.len(), true),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(checked(inserted(db, table@, rows(new@)))), r),
        ({
            let k = new@.len();
            let a = Cost { peak: k + c.peak, ..then(c, insert_cost(sc@, k)) };
            paid(b0, final(m).work(), after(1, ended(a, inserted(db, table@, rows(new@)), table@, k, k, Seq::empty(), 0)), r)
        }),
{
    hide(table_wf);
    hide(schema_wf);
    proof {
        reveal(ended);
    }
    let ghost n = table@;
    let ghost k = new@.len();
    let ghost a = Cost { peak: k + c.peak, ..then(c, insert_cost(sc@, k)) };
    let hd = head_exec(true, table);
    let ghost view0 = m.view();
    proof {
        lemma_none_gone(db[n]);
        lemma_with_same(db, n);
        assert(rows(new@).len() == k);
        assert(k * sc@.idx.len() >= 0 && k * (1 + sc@.idx.len()) >= 0) by (nonlinear_arith);
    }
    let r = insert_rows(m, &hd, sc, new.all(), Ghost(n), Ghost(db), Ghost(db[n].rows));
    let ghost b1 = m.work();
    let count = new.len();
    let r = match r {
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => Err(e),
        Ok(_) => {
            let none = nothing();
            assert(rows(none@) =~= Seq::empty());
            let r = settle(m, &hd, sc, table, new.all(), &none, true, Ghost(db), Ghost(db[n].rows));
            proof {
                let d = with_rows(db, n, insert_all(sc@, db[n].rows, rows(new@))->Ok_0);
                lemma_ended(b0, b1, m.work(), a, settle_cost(d, n, k, Seq::empty(), 0), k, !(r matches Err(DbErr::Store(_))));
            }
            match r {
                Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
                Err(DbErr::Sql(e)) => Err(e),
                Ok(_) => Ok(()),
            }
        },
    };
    m.give(new.free());
    match r {
        Ok(_) => Ok(Out::Count(count as u64)),
        Err(e) => {
            proof {
                lemma_with_same(db, n);
                lemma_stores_map(view0, m.view(), db);
            }
            Err(DbErr::Sql(e))
        },
    }
}

pub proof fn lemma_insert_ends(n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    requires
        db.dom().contains(n),
    ensures
        ({
            let k = rws.len();
            let a = Cost { peak: k, ..insert_cost(db[n].schema, k) };
            insert_ends(db[n], n, cols, rws, args, db) == match plan_insert(db[n], n, cols, rws, args) {
                Err(e) => a,
                Ok(new) => ended(a, inserted(db, n, new), n, k, k, Seq::empty(), 0),
            }
        }),
{
    hide(insert_all);
    reveal(insert_ends);
    reveal(ended);
}

/// It is no less than the cost of the query.
pub proof fn lemma_insert_select_more(n: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    requires
        db.dom().contains(n),
    ensures
        no_dearer(source_cost(db[n].schema, n, cols, q, args, db), insert_select_ends(db[n], n, cols, q, args, db)),
{
    lemma_insert_select_ends(n, cols, q, args, db);
    reveal(ended);
}

pub proof fn lemma_insert_select_ends(n: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    requires
        db.dom().contains(n),
    ensures
        ({
            let c = source_cost(db[n].schema, n, cols, q, args, db);
            insert_select_ends(db[n], n, cols, q, args, db) == match plan_select(db[n].schema, n, cols, q, args, db) {
                Err(e) => c,
                Ok(new) => ended(
                    Cost { peak: new.len() + c.peak, ..then(c, insert_cost(db[n].schema, new.len())) },
                    inserted(db, n, new),
                    n,
                    new.len(),
                    new.len(),
                    Seq::empty(),
                    0,
                ),
            }
        }),
{
    hide(insert_all);
    reveal(insert_select_ends);
    reveal(ended);
}

pub proof fn lemma_table_at(db: SDb, n: Name)
    requires
        db_wf(db),
        db.dom().contains(n),
    ensures
        table_wf(db[n]),
        tbl(db[n].schema, db[n].rows) == db[n],
{
    reveal(db_wf);
}

/// Nothing was taken out.
proof fn lemma_none_gone(t: STable)
    ensures
        fresh(t.schema, t.rows, Seq::empty()),
        grow(t.schema, t.rows, Seq::empty()) == t.rows,
{
}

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
        tied(db),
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
    hide(sem_one);
    proof {
        lemma_cost_insert(table@, names(cols@), rowsv(rws@), args@, db);
    }
    let ghost b0 = m.work();
    match need_schema(m, table, Ghost(db)) {
        Ok(sc) => insert_vals(m, table, &sc, cols, rws, args, Ghost(b0), Ghost(db)),
        Err(e) => {
            proof {
                if e is Sql {
                    lemma_sem_insert(table@, names(cols@), rowsv(rws@), args@, db);
                }
            }
            Err(e)
        },
    }
}

/// INSERT .. VALUES into a table that there is, whose schema was read since `b0`.
#[verifier::spinoff_prover]
fn insert_vals<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: &Schema,
    cols: &Vec<Vec<u8>>,
    rws: &Vec<Vec<PExpr>>,
    args: Args,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            sem_one(SStmt::Insert { table: table@, cols: names(cols@), rows: rowsv(rws@) }, args@, db),
            r,
        ),
        paid(b0, final(m).work(), after(1, insert_ends(db[table@], table@, names(cols@), rowsv(rws@), args@, db)), r),
{
    hide(sem_one);
    proof {
        lemma_sem_insert(table@, names(cols@), rowsv(rws@), args@, db);
        lemma_insert_ends(table@, names(cols@), rowsv(rws@), args@, db);
    }
    let Tracked(mut places) = m.take(Ghost(rws@.len()));
    let new = plan_insert_exec(sc, table, cols, rws, args, Ghost(db[table@]), Tracked(&mut places));
    m.give(Tracked(places));
    let new = match new {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(v) => v,
    };
    proof {
        lemma_plan_len(db[table@], table@, names(cols@), rowsv(rws@), args@);
        lemma_at_table(*m, db, table@);
        lemma_table_at(db, table@);
    }
    put_new(m, table, sc, new, Ghost(b0), Ghost(free_of_charge()), Ghost(db))
}

/// The one table of an UPDATE or DELETE.
/// `sem::plan_select`
#[verifier::spinoff_prover]
pub fn source_exec<M: OrderedMap>(m: &mut Meter<M>, sc: &Schema, table: &Vec<u8>, cols: &Vec<Vec<u8>>, q: &Comp, args: Args, Ghost(db): Ghost<SDb>) -> (r:
    Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            source_cost(sc@, table@, names(cols@), q@, args@, db),
            if r is Ok { r->Ok_0@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && plan_select(sc@, table@, names(cols@), q@, args@, db) == Ok::<Seq<SRow>, SqlErr>(
                rows(v@),
            ) && wide(v@, sc@.cols.len()),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && plan_select(sc@, table@, names(cols@), q@, args@, db) == Err::<
                Seq<SRow>,
                SqlErr,
            >(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(bind_comp);
    hide(comp_reads);
    hide(comp_rows);
    proof {
        reveal(plan_select);
        reveal(source_cost);
        reveal(check_source);
    }
    let ghost w0 = m.work();
    proof {
        lemma_comp(q@, None, args@, db);
    }
    let cs = match target_exec(sc, table, cols) {
        Ok(x) => x,
        Err(e) => return Err(DbErr::Sql(e)),
    };
    let x = match bind_comp_exec(m, q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if x.tys_exec().len() != cs.len() {
        return Err(DbErr::Sql(SqlErr::WrongCount));
    }
    if !fit_all_exec(x.tys_exec(), &cs, &sc.cols) {
        return Err(DbErr::Sql(SqlErr::WrongType));
    }
    let given = match bound_comp_exec(m, x, q, None, args, Ghost(w0), Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut new = given.rows;
    fill_all(&mut new, &cs, &sc.cols);
    Ok(new)
}

#[verifier::spinoff_prover]
fn exec_insert_select<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, cols: &Vec<Vec<u8>>, q: &Comp, args: Args, Ghost(db): Ghost<SDb>) -> (r:
    Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::InsertSelect { table: table@, cols: names(cols@), q: q@ }, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::InsertSelect { table: table@, cols: names(cols@), q: q@ }, args@, db), r),
{
    hide(sem_one);
    proof {
        lemma_cost_insert_select(table@, names(cols@), q@, args@, db);
        lemma_sem_insert_select(table@, names(cols@), q@, args@, db);
        if db.dom().contains(table@) {
            lemma_insert_select_ends(table@, names(cols@), q@, args@, db);
            lemma_insert_select_more(table@, names(cols@), q@, args@, db);
        }
    }
    let ghost b0 = m.work();
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let new = match source_exec(m, &sc, table, cols, q, args, Ghost(db)) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    proof {
        lemma_at_table(*m, db, table@);
        lemma_table_at(db, table@);
    }
    put_new(m, table, &sc, new, Ghost(b0), Ghost(source_cost(db[table@].schema, table@, names(cols@), q@, args@, db)), Ghost(db))
}

pub fn one_tab(hd: Vec<u8>, sc: Schema, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Vec<Tab>)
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

/// Replaces the rows `gone` by the rows `new`; those of `base` stay.
#[verifier::spinoff_prover]
pub fn replace_rows<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    new: &Vec<Row>,
    Ghost(base): Ghost<Seq<SRow>>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        fresh(sc@, base, rows(gone@)),
        grow(sc@, base, rows(gone@)) == db[n].rows,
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
            Ok(_) => insert_all(sc@, base, rows(new@)) matches Ok(rs) && ready(*final(m), with_rows(db, n, rs)),
            Err(DbErr::Sql(e)) => insert_all(sc@, base, rows(new@)) == Err::<Seq<SRow>, SqlErr>(e) && ready(
                *final(m),
                db,
            ) && final(m).view() == old(m).view(),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    let ghost view0 = m.view();
    let ghost e = 1 + sc@.idx.len();
    assert((gone@.len() + new@.len()) * e == gone@.len() * e + new@.len() * e) by (nonlinear_arith);
    assert(gone@.len() * e >= 0 && new@.len() * e >= 0) by (nonlinear_arith);
    let ghost g = sc@.idx.len();
    assert(gone@.len() * g >= 0 && new@.len() * g >= 0) by (nonlinear_arith);
    proof {
        lemma_at_table(*m, db, n);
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

/// What `query::pick` finds for an UPDATE of the table `t`: the new rows, and those they replace.
pub open spec fn picked(t: STable, p: SRExpr, o: Seq<SRExpr>, new: Seq<Row>, old: Seq<Row>) -> bool {
    let st = pick_stage(p, o, t.schema.cols.len());
    &&& new.len() == given(st, seq![t])
    &&& kept_of(st, seq![t]) == new.len()
    &&& collect(SStage { pred: p, out: o, cap: None }, t.rows) == Ok::<Seq<SRow>, SqlErr>(rows(new))
    &&& rows(old) == hits(p, t.rows)
    &&& wide(new, o.len())
    &&& wide(old, t.schema.cols.len())
    &&& new.len() == old.len()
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
        tied(db),
        out@.len() == sc@.cols.len(),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            out_count(checked(updated(db, table@, rv(pred), rvs(out@)))),
            r,
        ),
        paid(b0, final(m).work(), after(1, update_ends(db[table@], table@, rv(pred), rvs(out@), db)), r),
{
    hide(schema_wf);
    hide(update_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(insert_all);
    hide(collect);
    hide(hits);
    hide(kept);
    proof {
        reveal(ended);
        reveal(update_ends);
    }
    let ghost n = table@;
    let ghost p = rv(pred);
    let ghost o = rvs(out@);
    let ghost b1 = m.work();
    let ghost view0 = m.view();
    let look = !keeps_key_exec(&sc, &out);
    let still = quiet_exec(&sc, &out);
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
    finish_update(m, table, tabs, new, old, look, still, Ghost(p), Ghost(o), Ghost(b0), Ghost(db))
}

pub proof fn lemma_rows_wide(t: STable)
    requires
        table_wf(t),
    ensures
        forall|i: int| 0 <= i < t.rows.len() ==> (#[trigger] t.rows[i]).len() == t.schema.cols.len(),
{
    assert forall|i: int| 0 <= i < t.rows.len() implies (#[trigger] t.rows[i]).len() == t.schema.cols.len() by {
        assert(row_ok(t.schema, t.rows[i]));
    }
}

/// The rows `gone` of the table become `new`: what is left of an UPDATE that began with the bill `b0`, once they are known.
#[verifier::spinoff_prover]
pub fn finish_update<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    tabs: Vec<Tab>,
    new: Pile<Row>,
    gone: Pile<Row>,
    look: bool,
    still: bool,
    Ghost(p): Ghost<SRExpr>,
    Ghost(o): Ghost<Seq<SRExpr>>,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db.dom().contains(table@),
        tabs@.len() == 1,
        at_table(db, table@, tabs@[0].schema@, tabs@[0].head@),
        tied(db),
        look == !keeps_key(db[table@].schema, o),
        still == quiet(db[table@].schema, o),
        o.len() == db[table@].schema.cols.len(),
        picked(db[table@], p, o, new@, gone@),
        spent(
            Work { reads: b0.reads + 1, ..b0 },
            old(m).work(),
            collect_cost(pick_stage(p, o, db[table@].schema.cols.len()), seq![db[table@]]),
            2 * new@.len(),
            true,
        ),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(checked(updated(db, table@, p, o))), r),
        paid(b0, final(m).work(), after(1, update_ends(db[table@], table@, p, o, db)), r),
{
    hide(schema_wf);
    hide(update_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(insert_all);
    hide(collect);
    hide(hits);
    hide(kept);
    proof {
        reveal(ended);
        reveal(update_ends);
    }
    let ghost n = table@;
    let ghost sc = tabs@[0].schema;
    let ghost b1 = Work { reads: b0.reads + 1, ..b0 };
    let ghost b2 = m.work();
    let ghost view0 = m.view();
    proof {
        lemma_table_at(db, n);
        lemma_split(sc@, db[n].rows, p);
        lemma_rows_wide(db[n]);
        lemma_picked_made(p, o, db[n].rows);
    }
    let r = become_new(m, &tabs[0].head, &tabs[0].schema, gone.all(), new.all(), still, Ghost(o), Ghost(kept(p, db[n].rows)), Ghost(n), Ghost(db));
    proof {
        lemma_update_bill(b0, b1, b2, m.work(), db[n], p, o, new@.len(), !(r matches Err(DbErr::Store(_))));
    }
    let ghost b3 = m.work();
    let r = match r {
        Ok(_) => {
            proof {
                if !look {
                    lemma_keys_stay(sc@, db[n].rows, p, o, insert_all(sc@, kept(p, db[n].rows), rows(new@))->Ok_0);
                }
            }
            settle(m, &tabs[0].head, &tabs[0].schema, table, new.all(), gone.all(), look, Ghost(db), Ghost(kept(p, db[n].rows)))
        },
        Err(e) => Err(e),
    };
    let count = new.len();
    match r {
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            m.give(gone.free());
            m.give(new.free());
            proof {
                lemma_stores_map(view0, m.view(), db);
            }
            return Err(DbErr::Sql(e));
        },
        Ok(_) => {},
    }
    m.give(gone.free());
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
        tied(db),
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
    hide(sem_one);
    hide(bind_update);
    if any_waits_exec(args.subs) {
        return exec_each(m, table, Some(sets), wher, args, Ghost(db));
    }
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

/// Takes out the rows `gone`; those of `base` stay.
#[verifier::spinoff_prover]
pub fn remove_rows<M: OrderedMap>(
    m: &mut Meter<M>,
    hd: &Vec<u8>,
    sc: &Schema,
    gone: &Vec<Row>,
    Ghost(base): Ghost<Seq<SRow>>,
    Ghost(n): Ghost<Name>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, base)),
        fresh(sc@, base, rows(gone@)),
        grow(sc@, base, rows(gone@)) == db[n].rows,
        wide(gone@, sc@.cols.len()),
    ensures
        spent(old(m).work(), final(m).work(), move_cost(sc@, gone@.len()), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, base)),
            Err(_) => broken(*final(m)),
        },
{
    proof {
        lemma_at_table(*m, db, n);
        assert(rows(gone@).take(gone@.len() as int) =~= rows(gone@));
    }
    del_rows(m, hd, sc, gone, gone.len(), Ghost(n), Ghost(db), Ghost(base))
}

/// DELETE once its condition is bound. `b0`: before the schema was read.
#[verifier::spinoff_prover]
fn run_delete<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: Schema, pred: XExpr, Ghost(b0): Ghost<Work>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db.dom().contains(table@),
        at_table(db, table@, sc@, head(true, table@)),
        tied(db),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(
            *old(m),
            *final(m),
            db,
            out_count(settled(deleted(db, table@, rv(pred)))),
            r,
        ),
        paid(b0, final(m).work(), after(1, delete_ends(db[table@], table@, rv(pred), db)), r),
{
    hide(delete_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    hide(kept);
    proof {
        reveal(ended_gone);
        reveal(delete_ends);
    }
    let ghost n = table@;
    let ghost p = rv(pred);
    let ghost b1 = m.work();
    let ghost view0 = m.view();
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
    finish_delete(m, table, tabs, new, old, Ghost(p), Ghost(b0), Ghost(db))
}

/// The two ways to say which rows go.
pub proof fn lemma_kept_hits(p: SRExpr, rs: Seq<SRow>)
    ensures
        kept(p, rs) == without_rows(rs, hits(p, rs)),
        crate::change::within(hits(p, rs), rs),
{
    reveal(without_rows);
    let f = |r: SRow| is_hit(p, r);
    let h = hits(p, rs);
    crate::returning::lemma_hits_filter(p, rs);
    crate::fall::lemma_filter_within(rs, f);
    let a = |r: SRow| !is_hit(p, r);
    let b = |r: SRow| !h.contains(r);
    assert forall|i: int| 0 <= i < rs.len() implies a(#[trigger] rs[i]) == b(rs[i]) by {
        crate::fall::lemma_filter_has(rs, f, rs[i]);
    }
    crate::fall::lemma_filter_same(rs, a, b);
}

/// The same of a DELETE: the rows `gone` go. `new` is as many rows of nothing.
#[verifier::spinoff_prover]
pub fn finish_delete<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    tabs: Vec<Tab>,
    new: Pile<Row>,
    gone: Pile<Row>,
    Ghost(p): Ghost<SRExpr>,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db.dom().contains(table@),
        tabs@.len() == 1,
        at_table(db, table@, tabs@[0].schema@, tabs@[0].head@),
        tied(db),
        picked(db[table@], p, Seq::empty(), new@, gone@),
        spent(
            Work { reads: b0.reads + 1, ..b0 },
            old(m).work(),
            collect_cost(pick_stage(p, Seq::empty(), db[table@].schema.cols.len()), seq![db[table@]]),
            2 * new@.len(),
            true,
        ),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(settled(deleted(db, table@, p))), r),
        paid(b0, final(m).work(), after(1, delete_ends(db[table@], table@, p, db)), r),
{
    hide(delete_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    hide(kept);
    proof {
        reveal(ended_gone);
        reveal(delete_ends);
    }
    let ghost n = table@;
    let ghost sc = tabs@[0].schema;
    let ghost b1 = Work { reads: b0.reads + 1, ..b0 };
    let ghost b2 = m.work();
    let ghost view0 = m.view();
    proof {
        lemma_table_at(db, n);
        lemma_split(sc@, db[n].rows, p);
        lemma_kept_hits(p, db[n].rows);
    }
    let r = remove_rows(m, &tabs[0].head, &tabs[0].schema, gone.all(), Ghost(kept(p, db[n].rows)), Ghost(n), Ghost(db));
    proof {
        lemma_delete_bill(b0, b1, b2, m.work(), db[n], p, gone@.len(), r is Ok);
    }
    if let Err(e) = r {
        return Err(DbErr::Store(e));
    }
    let ghost b3 = m.work();
    let count = gone.len();
    let mut tabs = tabs;
    let Tab { name: _, head, schema } = match tabs.pop() {
        Some(x) => x,
        None => {
            assert(false);
            return Err(DbErr::Sql(SqlErr::NoSuchTable));
        },
    };
    let r = settle_gone(m, head, schema, table, gone, Ghost(db));
    let ghost b4 = Work { held: (m.work().held + count) as nat, ..m.work() };
    proof {
        let d = with_rows(db, n, kept(p, db[n].rows));
        lemma_ended(b0, b3, b4, delete_cost(db[n], p), leave_cost(d, n, hits(p, db[n].rows)), 2 * count as nat, !(r matches Err(DbErr::Store(_))));
    }
    if let Err(DbErr::Store(e)) = r {
        return Err(DbErr::Store(e));
    }
    m.give(new.free());
    match r {
        Err(e) => {
            proof {
                lemma_stores_map(view0, m.view(), db);
            }
            Err(e)
        },
        Ok(_) => Ok(Out::Count(count as u64)),
    }
}

#[verifier::spinoff_prover]
fn exec_delete<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, wher: &Option<PExpr>, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Delete { table: table@, wher: oev(*wher) }, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Delete { table: table@, wher: oev(*wher) }, args@, db), r),
{
    hide(sem_one);
    hide(bind_cond);
    if any_waits_exec(args.subs) {
        return exec_each(m, table, None, wher, args, Ghost(db));
    }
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
    let env = Env { scope: &scope, args, group: None, cols: None };
    let pred = match bind_plain(wher, &env) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(p) => p,
    };
    run_delete(m, table, sc, pred, Ghost(b0), Ghost(db))
}

#[verifier::spinoff_prover]
fn exec_reshape<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, act: &Alter, Ghost(args): Ghost<SArgs>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Alter { table: table@, act: act@ }, args, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Alter { table: table@, act: act@ }, args, db), r),
{
    proof {
        lemma_cost_reshape(table@, act@, args, db);
        lemma_sem_reshape(table@, act@, args, db);
        assert(!db.dom().contains(table@) ==> alter_sem(table@, act@, db) == Err::<SDb, SqlErr>(SqlErr::NoSuchTable)) by {
            reveal(alter_sem);
        }
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    match crate::reshape::reshape_exec(m, table, sc, act, Ghost(db)) {
        Ok(_) => Ok(Out::Done),
        Err(e) => Err(e),
    }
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
    kind: JoinKind,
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
                &&& add_table(f@, t@, oev(*on), kind, args@, db) == Ok::<SFrom, SqlErr>(g@)
            },
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && add_table(
                f@,
                t@,
                oev(*on),
                kind,
                args@,
                db,
            ) == Err::<SFrom, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(add_table);
    proof {
        lemma_no_table(f@, t@, oev(*on), kind, args@, db);
    }
    let sc = match need_schema(m, &t.table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost f0 = f;
    let g = match add_table_exec(f, t, on, kind, args, &sc, Ghost(db)) {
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
            Some(t) => match add_table(from0(), t, None, JoinKind::Comma, args, db) {
                Err(e) => Err(e),
                Ok(f) => add_joins(f, q.joins, args, db),
            },
        },
{
}

/// `sem::bind_from`, and the tables to scan.
#[verifier::spinoff_prover]
pub fn exec_from<'a, M: OrderedMap>(m: &mut Meter<M>, q: &Select, args: Args<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<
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
    hide(add_table);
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
    f = match exec_table(m, f, &mut tabs, &mut more, first, &none, JoinKind::Comma, args, Ghost(db)) {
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
        f = match exec_table(m, f, &mut tabs, &mut more, &j.t, &j.on, j.kind, args, Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        i += 1;
    }
    Ok((f, tabs, more))
}

/// The tables of FROM are those that the query reads.
pub proof fn lemma_query_tabs(tabs: Seq<Tab>, more: Seq<Vec<Tab>>, f: SFrom, q: SQuery, db: SDb)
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

#[verifier::spinoff_prover]
fn exec_select<M: OrderedMap>(m: &mut Meter<M>, q: &Comp, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Select(q@), args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Select(q@), args@, db), r),
{
    hide(comp_rows);
    hide(comp_cost);
    proof {
        lemma_cost_select(q@, args@, db);
        lemma_sem_select(q@, args@, db);
    }
    match comp_rows_exec(m, q, None, args, Ghost(db)) {
        Ok(x) => Ok(Out::Rows(x.cols, x.rows.hand_over())),
        Err(e) => Err(e),
    }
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

pub proof fn lemma_steps_width(q: SStage, acc: Acc, s: Seq<SRow>)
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
    hide(insert_all);
    lemma_wf_at(db);
    if any_waits(args.subs) {
        lemma_each_wf(table, Some(sets), wher, args, db);
        return;
    }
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

proof fn lemma_sem_main_wf(q: SStmt, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_main(q, args, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    hide(sem_one);
    if let SStmt::Returning { stmt: main, items } = q {
        reveal(returning_sem);
        lemma_sem_one_wf(*main, args, db);
    } else {
        lemma_sem_one_wf(q, args, db);
    }
}

/// Whatever a statement does, the database after it is well formed: every row has its table's columns, of their types, NULL
/// only where allowed, and rows are in strict primary-key order, so that no two rows have the same key.
#[verifier::spinoff_prover]
pub proof fn lemma_sem_wf(q: SStmt, params: Seq<SVal>, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem(q, params, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    if let SStmt::With { subs, main } = q {
        if let Ok(v) = known_subs(subs, params, db) {
            lemma_sem_main_wf(*main, top_args(params, v), db);
        }
    } else if let SStmt::IfNeeded { stmt: main } = q {
        lemma_sem_one_wf(*main, no_subs(params), db);
    } else {
        lemma_sem_main_wf(q, no_subs(params), db);
    }
}

pub proof fn lemma_plan_select_width(sc: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    ensures
        plan_select(sc, name, cols, q, args, db) matches Ok(new) ==> forall|i: int|
            0 <= i < new.len() ==> (#[trigger] new[i]).len() == sc.cols.len(),
{
    hide(comp_rows);
    reveal(plan_select);
}

#[verifier::spinoff_prover]
proof fn lemma_insert_select_wf(table: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::InsertSelect { table, cols, q }, args, db) matches Ok((d, _)) ==> db_wf(d),
{
    hide(table_wf);
    reveal(db_wf);
    reveal(stores);
    lemma_sem_insert_select(table, cols, q, args, db);
    if db.dom().contains(table) {
        let t = db[table];
        if let Ok(new) = plan_select(t.schema, table, cols, q, args, db) {
            assert(t == tbl(t.schema, t.rows));
            lemma_plan_select_width(t.schema, table, cols, q, args, db);
            lemma_insert_all_wf(t.schema, t.rows, new);
            if let Ok(rs) = insert_all(t.schema, t.rows, new) {
                lemma_db_insert(db, table, tbl(t.schema, rs));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_drop_index_wf(name: Name, table: Name, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::DropIndex { name, table }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    lemma_wf_at(db);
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
}

#[verifier::spinoff_prover]
proof fn lemma_create_index_wf(name: Name, table: Name, cols: Seq<Name>, uniq: bool, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::CreateIndex { name, table, cols, uniq }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(table_wf);
    hide(schema_wf);
    hide(idx_wf);
    hide(make_index);
    lemma_wf_at(db);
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
}

#[verifier::spinoff_prover]
proof fn lemma_alter_wf(table: Name, word: bool, col: SColDef, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::AddColumn { table, word, col }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(table_wf);
    hide(schema_wf);
    hide(new_col);
    hide(more_cols);
    lemma_wf_at(db);
    lemma_sem_alter(table, word, col, args, db);
    if db.dom().contains(table) {
        if let Ok(c) = new_col(db[table].schema.cols, col) {
            if can_fill(db[table], c) {
                lemma_more_cols(db[table], col, c);
                lemma_db_insert(db, table, more_cols(db[table], c));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reshape_wf(table: Name, act: SAlter, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::Alter { table, act }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    lemma_sem_reshape(table, act, args, db);
    crate::reshape::lemma_alter_ok(table, act, db);
}

#[verifier::spinoff_prover]
proof fn lemma_insert_wf(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::Insert { table, cols, rows }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(schema_wf);
    lemma_wf_at(db);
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
}

#[verifier::spinoff_prover]
proof fn lemma_delete_wf(table: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Delete { table, wher }, args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(table_wf);
    hide(bind_cond);
    lemma_wf_at(db);
    if any_waits(args.subs) {
        lemma_each_wf(table, None, wher, args, db);
        return;
    }
    lemma_sem_delete(table, wher, args, db);
    if db.dom().contains(table) {
        let t = db[table];
        let cx = Cx { scope: scope_of(table, t.schema.cols), args, group: None, cols: Seq::empty() };
        if let Ok(w) = bind_cond(wher, cx, Seq::empty()) {
            lemma_split(t.schema, t.rows, w.e);
            lemma_db_insert(db, table, tbl(t.schema, kept(w.e, t.rows)));
            let d = with_rows(db, table, kept(w.e, t.rows));
            crate::ties::lemma_kin_rows(db, table, kept(w.e, t.rows));
            crate::fall::lemma_cut_tied(d);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sem_one_wf(q: SStmt, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(q, args, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    crate::stay::lemma_one_tied(q, args, db);
    match q {
        SStmt::Create { name, cols, cons } => {
            crate::stay::lemma_create_ok(name, cols, cons, args, db);
        },
        SStmt::Drop { name } => {
            crate::stay::lemma_drop_ok(name, args, db);
        },
        SStmt::CreateIndex { name, table, cols, uniq } => {
            lemma_create_index_wf(name, table, cols, uniq, args, db);
        },
        SStmt::AddColumn { table, word, col } => {
            lemma_alter_wf(table, word, col, args, db);
        },
        SStmt::Alter { table, act } => {
            lemma_reshape_wf(table, act, args, db);
        },
        SStmt::DropIndex { name, table } => {
            lemma_drop_index_wf(name, table, args, db);
        },
        SStmt::Insert { table, cols, rows } => {
            lemma_insert_wf(table, cols, rows, args, db);
        },
        SStmt::InsertSelect { table, cols, q } => lemma_insert_select_wf(table, cols, q, args, db),
        SStmt::Upsert { src, on } => crate::upsert::lemma_upsert_wf(*src, on, args, db),
        SStmt::Select(s) => {
            lemma_sem_select(s, args, db);
        },
        SStmt::Update { table, sets, wher } => {
            lemma_sem_update_wf(table, sets, wher, args, db);
        },
        SStmt::Delete { table, wher } => {
            lemma_delete_wf(table, wher, args, db);
        },
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => {
            lemma_sem_txn(args, db);
        },
        SStmt::With { .. } | SStmt::IfNeeded { .. } | SStmt::Returning { .. } => {
            reveal(sem_one);
        },
    }
}

pub proof fn lemma_wf_at(db: SDb)
    requires
        db_wf(db),
    ensures
        forall|n: Name| #[trigger] db.dom().contains(n) ==> table_wf(db[n]) && n.len() <= MAX_NAME,
        forall|n: Name| db_wf(#[trigger] db.remove(n)),
{
    hide(table_wf);
    reveal(db_wf);
    reveal(stores);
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
    reveal(db_wf);
    reveal(stores);
    assert(table_wf(db[n]));
    lemma_table_idx(db, n, idx);
    lemma_db_insert(db, n, with_idx(db, n, idx)[n]);
}

pub proof fn lemma_db_insert(db: SDb, n: Name, t: STable)
    requires
        db_wf(db),
        table_wf(t),
        n.len() <= MAX_NAME,
    ensures
        db_wf(db.insert(n, t)),
{
    hide(table_wf);
    reveal(db_wf);
    reveal(stores);
    assert forall|x: Name| #[trigger] db.insert(n, t).dom().contains(x) implies table_wf(db.insert(n, t)[x]) && x.len() <= MAX_NAME by {
        if x != n {
            assert(db.dom().contains(x));
        }
    }
}

pub proof fn lemma_plan_width(t: STable, n: Name, cols: Seq<Name>, rws: Seq<Seq<SExpr>>, args: SArgs)
    ensures
        plan_insert(t, n, cols, rws, args) matches Ok(new) ==> forall|i: int|
            0 <= i < new.len() ==> (#[trigger] new[i]).len() == t.schema.cols.len(),
{
    reveal(plan_insert);
    let tc = t.schema.cols;
    let cs = if cols.len() == 0 {
        Ok(all_cols(tc.len()))
    } else {
        bind_cols(scope_of(n, tc), cols)
    };
    if let Ok(cs) = cs {
        if let Ok(rs) = bind_rows(rws, cs, tc, Cx { scope: Seq::empty(), args, group: None, cols: Seq::empty() }) {
            let full = rs.map_values(|es: Seq<SRExpr>| place(cs, es, tc.len(), |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(tc[j].default)));
            lemma_eval_rows_len(full, tc.len());
        }
    }
}

// ---- the entry points ----

/// Runs a statement that is already parsed (a prepared statement), on a map that counts what it is asked for: the statement does
/// what it means, for no more than `cost::cost` says.
#[verifier::spinoff_prover]
pub fn execute_on<M: OrderedMap>(m: &mut Meter<M>, q: &Stmt, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r),
        paid(old(m).work(), final(m).work(), cost(q@, vals(params@), db), r),
{
    hide(sem_one);
    reveal(cost_with);
    match q {
        Stmt::With { subs, main } => {
            let ghost b0 = m.work();
            let (v, places) = match knowns_exec(m, subs, params, Ghost(db)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let ghost b1 = m.work();
            let args = Args { params, subs: &v, outer: None };
            assert(args@ == top_args(vals(params@), subsv(v@)));
            let r = execute_main(m, main, args, Ghost(db));
            if let Err(DbErr::Store(e)) = r {
                return Err(DbErr::Store(e));
            }
            m.give(places);
            r
        },
        Stmt::IfNeeded { stmt: main } => {
            let none: Vec<Sub> = Vec::new();
            let args = Args { params, subs: &none, outer: None };
            assert(subsv(none@) =~= Seq::empty());
            assert(args@ == no_subs(vals(params@)));
            match execute_one(m, main, args, Ghost(db)) {
                Err(DbErr::Sql(e)) => if needless_exec(main, &e) {
                    Ok(Out::Done)
                } else {
                    Err(DbErr::Sql(e))
                },
                r => r,
            }
        },
        _ => {
            let none: Vec<Sub> = Vec::new();
            let args = Args { params, subs: &none, outer: None };
            assert(subsv(none@) =~= Seq::empty());
            assert(args@ == no_subs(vals(params@)));
            execute_main(m, q, args, Ghost(db))
        },
    }
}

/// `sem::sem_main`
fn execute_main<M: OrderedMap>(m: &mut Meter<M>, q: &Stmt, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_main(q@, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_main(q@, args@, db), r),
{
    hide(sem_one);
    match q {
        Stmt::Returning { stmt: main, items } => crate::returning::exec_returning(m, main, items, args, Ghost(db)),
        _ => execute_one(m, q, args, Ghost(db)),
    }
}

fn needless_exec(q: &Stmt, e: &SqlErr) -> (r: bool)
    ensures
        r == needless(q@, *e),
{
    match q {
        Stmt::Create { .. } => matches!(e, SqlErr::TableExists),
        Stmt::CreateIndex { .. } => matches!(e, SqlErr::IndexExists),
        Stmt::Drop { .. } => matches!(e, SqlErr::NoSuchTable),
        Stmt::DropIndex { .. } => matches!(e, SqlErr::NoSuchIndex),
        _ => false,
    }
}

proof fn lemma_with_alone(q: SStmt, args: SArgs, db: SDb)
    requires
        q is With || q is IfNeeded || q is Returning,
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
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(q@, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(q@, args@, db), r),
{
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
        Stmt::Alter { table, act } => exec_reshape(m, table, act, Ghost(args@), Ghost(db)),
        Stmt::Insert { table, cols, rows } => exec_insert(m, table, cols, rows, args, Ghost(db)),
        Stmt::InsertSelect { table, cols, q } => exec_insert_select(m, table, cols, q, args, Ghost(db)),
        Stmt::Upsert { src, on } => crate::upsert::exec_upsert(m, src, on, args, Ghost(db)),
        Stmt::Select(s) => exec_select(m, s, args, Ghost(db)),
        Stmt::Update { table, sets, wher } => exec_update(m, table, sets, wher, args, Ghost(db)),
        Stmt::Delete { table, wher } => exec_delete(m, table, wher, args, Ghost(db)),
        Stmt::Begin | Stmt::Commit | Stmt::Rollback => Err(DbErr::Sql(SqlErr::TxnControl)),
        Stmt::With { .. } | Stmt::IfNeeded { .. } | Stmt::Returning { .. } => {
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
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem(q@, vals(params@), db), r.0),
        paid(no_work(), r.1@, cost(q@, vals(params@), db), r.0),
{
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
        tied(db),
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
        tied(db),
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

/// What a text leaves of a database is a database again.
pub proof fn lemma_text_tied(sql: Seq<u8>, params: Seq<SVal>, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_text(sql, params, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    if exists|q: SStmt| is_text(sql, q) {
        lemma_sem_wf(choose|q: SStmt| is_text(sql, q), params, db);
    }
}

impl<M: OrderedMap> Session<M> {
    pub open spec fn ok(&self) -> bool {
        ready(self.map, self.db@) && tied(self.db@)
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
            crate::stay::lemma_tied_empty();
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
        proof {
        }
        let ghost want = sem_text(sql@, vals(params@), self.db@);
        proof {
            lemma_held_wf(self.map, self.db@);
            lemma_text_tied(sql@, vals(params@), self.db@);
        }
        let (r, bill) = execute(&mut self.map, sql, params, Ghost(self.db@));
        self.bill = bill;
        if r.is_ok() {
            self.db = Ghost(want->Ok_0.0);
        }
        r
    }
}

} // verus!
