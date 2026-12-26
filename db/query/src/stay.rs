//! Every statement keeps the tables tied together (`sem::tied`), statement by statement, and what CREATE TABLE and DROP TABLE do is well formed.
use crate::ast::*;
use crate::cases::*;
use crate::cost::*;
use crate::exec::*;
use crate::layout::*;
use crate::sem::*;
use crate::sub::*;
use crate::ties::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// The foreign keys come after.
pub proof fn lemma_no_links(cols: Seq<SColDef>, cons: Seq<STabCon>)
    ensures
        make_schema(cols, cons) matches Ok(sc) ==> sc.links.len() == 0 && sc.kids.len() == 0,
{
    if let Ok(sc) = make_base(cols, tab_pks(cons)) {
        lemma_uniqs_links(sc, col_uniqs(cols) + tab_uniqs(cons));
        if let Ok(s) = add_uniqs(sc, col_uniqs(cols) + tab_uniqs(cons)) {
            lemma_checks_links(s, col_checks(cols) + tab_checks(cons));
        }
    }
}

proof fn lemma_uniqs_links(sc: SSchema, us: Seq<Seq<Name>>)
    ensures
        add_uniqs(sc, us) matches Ok(s) ==> s.links == sc.links && s.kids == sc.kids,
    decreases us.len(),
{
    if us.len() > 0 {
        lemma_uniqs_links(sc, us.drop_last());
    }
}

proof fn lemma_checks_links(sc: SSchema, es: Seq<SExpr>)
    ensures
        add_checks(sc, es) matches Ok(s) ==> s.links == sc.links && s.kids == sc.kids,
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_checks_links(sc, es.drop_last());
    }
}

pub proof fn lemma_links_len(sc: SSchema, name: Name, fs: Seq<(Seq<Name>, SFk)>, db: SDb)
    requires
        sc.links.len() == 0,
    ensures
        add_links(sc, name, fs, db) matches Ok(s) ==> s.links.len() == fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_links_len(sc, name, fs.drop_last(), db);
    }
}

/// A schema with its foreign keys is well formed, and so is the database with its table.
pub proof fn lemma_new_table(name: Name, sc: SSchema, fs: Seq<(Seq<Name>, SFk)>, db: SDb)
    requires
        db_wf(db),
        schema_wf(sc),
        sc.links.len() == 0,
        name.len() <= MAX_NAME,
    ensures
        add_links(sc, name, fs, db) matches Ok(s) ==> {
            let d = db.insert(name, STable { schema: s, rows: Seq::empty() });
            &&& schema_wf(s)
            &&& db_wf(d)
            &&& s.kids == sc.kids
            &&& forall|k: int| 0 <= k < s.links.len() ==> d.dom().contains((#[trigger] s.links[k]).table)
        },
{
    lemma_add_links(sc, name, fs, db);
    if let Ok(s) = add_links(sc, name, fs, db) {
        let t = STable { schema: s, rows: Seq::empty() };
        assert(schema_wf(s)) by {
            reveal(schema_wf);
        }
        assert(table_wf(t)) by {
            reveal(table_wf);
        }
        lemma_db_insert(db, name, t);
    }
}

pub proof fn lemma_create_ok(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Create { name, cols, cons }, args, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    let fs = col_fks(cols) + tab_fks(cons);
    lemma_sem_create(name, cols, cons, args, db);
    lemma_make_schema(cols, cons);
    lemma_no_links(cols, cons);
    if !db.dom().contains(name) && name.len() <= MAX_NAME {
        if let Ok(sc) = make_schema(cols, cons) {
            lemma_new_table(name, sc, fs, db);
            lemma_add_links(sc, name, fs, db);
            if let Ok(s) = add_links(sc, name, fs, db) {
                let d = db.insert(name, STable { schema: s, rows: Seq::empty() });
                assert forall|k: int| 0 <= k < s.links.len() implies {
                    let l = #[trigger] s.links[k];
                    (l.table == name || db.dom().contains(l.table)) && link_fits(l, s, if l.table == name {
                        s
                    } else {
                        db[l.table].schema
                    })
                } by {
                    let l = s.links[k];
                    assert(link_fits(l, sc, if l.table == name { sc } else { db[l.table].schema }));
                }
                lemma_tied_create(db, name, s);
                lemma_adopted(d, s.links, name);
                lemma_but_kids(d, adopted(d, s.links, name));
            }
        }
    }
}

pub proof fn lemma_drop_ok(name: Name, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Drop { name }, args, db) matches Ok(w) ==> db_wf(w.0) && tied(w.0),
{
    lemma_sem_drop(name, args, db);
    if db.dom().contains(name) && without(db[name].schema.kids, name).len() == 0 {
        let d = disowned(db, db[name].schema.links, name);
        lemma_tied_drop(db, name);
        lemma_but_kids(db, d);
        lemma_wf_less(d, name);
    }
}

proof fn lemma_wf_less(db: SDb, name: Name)
    requires
        db_wf(db),
    ensures
        db_wf(db.remove(name)),
{
    reveal(db_wf);
    assert forall|x: Name| #[trigger] db.remove(name).dom().contains(x) implies table_wf(db.remove(name)[x]) && x.len() <= MAX_NAME by {
        assert(db.dom().contains(x));
    }
}

/// What a statement on rows leaves was checked.
proof fn lemma_tied_checked(db: SDb, n: Name, r: Res<(SDb, nat)>)
    requires
        tied(db),
        db.dom().contains(n),
        r matches Ok(w) ==> exists|rs: Seq<SRow>| w.0 == #[trigger] with_rows(db, n, rs),
    ensures
        checked(r) matches Ok(w) ==> tied(w.0),
{
    if let Ok(w) = checked(r) {
        let rs = choose|rs: Seq<SRow>| w.0 == #[trigger] with_rows(db, n, rs);
        lemma_tied_rows(db, n, rs);
    }
}

/// The same after a DELETE.
proof fn lemma_tied_settled(db: SDb, n: Name, r: Res<(SDb, nat)>)
    requires
        tied(db),
        db.dom().contains(n),
        r matches Ok(w) ==> exists|rs: Seq<SRow>| w.0 == #[trigger] with_rows(db, n, rs),
    ensures
        settled(r) matches Ok(w) ==> tied(w.0),
{
    if let Ok(w) = r {
        let rs = choose|rs: Seq<SRow>| w.0 == #[trigger] with_rows(db, n, rs);
        lemma_kin_rows(db, n, rs);
        crate::fall::lemma_cut_kin(w.0);
        reveal(tied);
    }
}

/// ALTER TABLE .. ADD COLUMN.
proof fn lemma_shape_more(t: STable, c: SCol)
    requires
        table_wf(t),
    ensures
        same_shape(t, more_cols(t, c)),
{
    reveal(table_wf);
    reveal(schema_wf);
    let u = more_cols(t, c);
    assert forall|i: int| 0 <= i < t.rows.len() implies key_of(u.schema, u.rows[i]) == key_of(t.schema, #[trigger] t.rows[i]) by {
        assert(row_ok(t.schema, t.rows[i]));
        assert(key_of(u.schema, u.rows[i]) =~= key_of(t.schema, t.rows[i]));
    }
    assert forall|k: int, i: int| 0 <= k < t.schema.links.len() && 0 <= i < t.rows.len() implies link_key(u.schema.links[k], u.rows[i]) == link_key(
        #[trigger] t.schema.links[k],
        #[trigger] t.rows[i],
    ) by {
        assert(row_ok(t.schema, t.rows[i]));
        assert(link_key(t.schema.links[k], u.rows[i]) =~= link_key(t.schema.links[k], t.rows[i]));
    }
}

proof fn lemma_less_at(cs: Seq<usize>, r: SRow, p: int)
    requires
        0 <= p < r.len(),
        r.len() <= MAX_COLS,
        !cs.contains(p as usize),
        forall|k: int| 0 <= k < cs.len() ==> #[trigger] cs[k] < r.len(),
    ensures
        less_col(cs, p).map_values(|c: usize| r.remove(p)[c as int]) == cs.map_values(|c: usize| r[c as int]),
{
    let (a, b) = (less_col(cs, p).map_values(|c: usize| r.remove(p)[c as int]), cs.map_values(|c: usize| r[c as int]));
    assert forall|k: int| 0 <= k < cs.len() implies a[k] == b[k] by {
        assert(cs[k] != p as usize);
    }
    assert(a =~= b);
}

/// ALTER TABLE .. DROP COLUMN, of a column that no key has.
proof fn lemma_shape_less(t: STable, p: int)
    requires
        table_wf(t),
        0 <= p < t.schema.cols.len(),
        !t.schema.pk.contains(p as usize),
        !linked(t.schema.links, p as usize),
    ensures
        same_shape(t, less_cols(t, p)),
{
    reveal(table_wf);
    reveal(schema_wf);
    let u = less_cols(t, p);
    let sc = t.schema;
    assert forall|k: int, j: int| 0 <= k < sc.links.len() && 0 <= j < sc.links[k].cols.len() implies u.schema.cols[u.schema.links[k].cols[j] as int].ty
        == sc.cols[#[trigger] sc.links[k].cols[j] as int].ty by {
        assert(!sc.links[k].cols.contains(p as usize));
        assert(sc.links[k].cols[j] != p as usize);
    }
    assert forall|j: int| 0 <= j < sc.pk.len() implies u.schema.cols[u.schema.pk[j] as int].ty == sc.cols[#[trigger] sc.pk[j] as int].ty by {
        assert(sc.pk[j] != p as usize);
    }
    assert forall|i: int| 0 <= i < t.rows.len() implies key_of(u.schema, u.rows[i]) == key_of(sc, #[trigger] t.rows[i]) by {
        assert(row_ok(sc, t.rows[i]));
        lemma_less_at(sc.pk, t.rows[i], p);
        assert(key_of(u.schema, u.rows[i]) =~= key_of(sc, t.rows[i]));
    }
    assert forall|k: int, i: int| 0 <= k < sc.links.len() && 0 <= i < t.rows.len() implies link_key(u.schema.links[k], u.rows[i]) == link_key(
        #[trigger] sc.links[k],
        #[trigger] t.rows[i],
    ) by {
        assert(row_ok(sc, t.rows[i]));
        assert(!sc.links[k].cols.contains(p as usize));
        lemma_less_at(sc.links[k].cols, t.rows[i], p);
        assert(link_key(u.schema.links[k], u.rows[i]) =~= link_key(sc.links[k], t.rows[i]));
    }
}

/// ALTER TABLE .. RENAME, of a table without foreign keys, its own or to it.
proof fn lemma_tied_rename(db: SDb, a: Name, b: Name)
    requires
        tied(db),
        db.dom().contains(a),
        !db.dom().contains(b),
        db[a].schema.links.len() == 0,
        db[a].schema.kids.len() == 0,
    ensures
        tied(db.remove(a).insert(b, db[a])),
{
    reveal(tied);
    reveal(refs_ok);
    let d = db.remove(a).insert(b, db[a]);
    assert forall|n: Name, k: int| #[trigger] link_at(d, n, k) implies n != b && link_at(db, n, k) && d[n] == db[n] && d.dom().contains(
        db[n].schema.links[k].table,
    ) && d[db[n].schema.links[k].table] == db[db[n].schema.links[k].table] by {
        assert(link_at(db, n, k));
        assert(db[db[n].schema.links[k].table].schema.kids.contains(n));
    }
    assert forall|p: Name, j: int| d.dom().contains(p) && 0 <= j < d[p].schema.kids.len() implies d.dom().contains(#[trigger] d[p].schema.kids[j])
        && links_to(d[d[p].schema.kids[j]].schema, p) by {
        assert(p != b);
        let c = db[p].schema.kids[j];
        assert(db.dom().contains(c) && links_to(db[c].schema, p));
        assert(c != a);
    }
    assert forall|p: Name| #[trigger] d.dom().contains(p) implies d[p].schema.kids.no_duplicates() by {
        if p != b {
            assert(db.dom().contains(p));
        }
    }
}

proof fn lemma_reshape_tied(table: Name, act: SAlter, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        alter_sem(table, act, db) matches Ok(d) ==> tied(d),
{
    reveal(alter_sem);
    if db.dom().contains(table) {
        let t = db[table];
        assert(table_wf(t)) by {
            reveal(db_wf);
        }
        let cols = t.schema.cols;
        match act {
            SAlter::RenameTable(n) => if !db.dom().contains(n) && t.schema.links.len() == 0 && t.schema.kids.len() == 0 {
                lemma_tied_rename(db, table, n);
            },
            SAlter::RenameColumn { word, from, to } => {
                crate::reshape::lemma_col_pos(cols, from);
                let p = col_pos(cols, from);
                if p < cols.len() {
                    lemma_tied_insert(db, table, col_named(t, p, to));
                }
            },
            SAlter::DropColumn { word, col } => {
                crate::reshape::lemma_col_pos(cols, col);
                let p = col_pos(cols, col);
                if p < cols.len() && !t.schema.pk.contains(p as usize) && !linked(t.schema.links, p as usize) {
                    lemma_shape_less(t, p);
                    lemma_tied_insert(db, table, less_cols(t, p));
                }
            },
        }
    }
}

proof fn lemma_create_index_tied(name: Name, table: Name, cols: Seq<Name>, uniq: bool, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::CreateIndex { name, table, cols, uniq }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_create_index(name, table, cols, uniq, args, db);
    if db.dom().contains(table) {
        if let Ok(x) = make_index(db[table].schema, table, name, cols, uniq) {
            lemma_tied_idx(db, table, db[table].schema.idx.push(x));
        }
    }
}

proof fn lemma_drop_index_tied(name: Name, table: Name, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::DropIndex { name, table }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_drop_index(name, table, args, db);
    if db.dom().contains(table) {
        lemma_tied_idx(db, table, db[table].schema.idx.remove(ix_pos(db[table].schema.idx, name)));
    }
}

proof fn lemma_add_column_tied(table: Name, word: bool, col: SColDef, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::AddColumn { table, word, col }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_alter(table, word, col, args, db);
    if db.dom().contains(table) {
        assert(table_wf(db[table])) by {
            reveal(db_wf);
        }
        if let Ok(c) = new_col(db[table].schema.cols, col) {
            lemma_shape_more(db[table], c);
            lemma_tied_insert(db, table, more_cols(db[table], c));
        }
    }
}

proof fn lemma_alter_tied(table: Name, act: SAlter, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Alter { table, act }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_reshape(table, act, args, db);
    lemma_reshape_tied(table, act, db);
}

proof fn lemma_insert_tied(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Insert { table, cols, rows }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_insert(table, cols, rows, args, db);
    if db.dom().contains(table) {
        if let Ok(new) = plan_insert(db[table], table, cols, rows, args) {
            lemma_tied_checked(db, table, inserted(db, table, new));
        }
    }
}

proof fn lemma_insert_select_tied(table: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::InsertSelect { table, cols, q }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_insert_select(table, cols, q, args, db);
    if db.dom().contains(table) {
        if let Ok(new) = plan_select(db[table].schema, table, cols, q, args, db) {
            lemma_tied_checked(db, table, inserted(db, table, new));
        }
    }
}

proof fn lemma_upsert_tied(src: Box<SStmt>, on: SOn, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Upsert { src, on }, args, db) matches Ok(w) ==> tied(w.0),
{
    lemma_sem_upsert(*src, on, args, db);
    reveal(upsert_sem);
    if db.dom().contains(into_table(*src)) {
        lemma_tied_checked(db, into_table(*src), upsert_sem(*src, on, args, db));
    }
}

proof fn lemma_each_tied(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
        any_waits(args.subs),
    ensures
        sem_one(change_stmt(n, sets, wher), args, db) matches Ok(w) ==> tied(w.0),
{
    hide(sem_one);
    hide(insert_all);
    reveal(swapped_rows);
    lemma_sem_each(n, sets, wher, args, db);
    reveal(each_sem);
    if db.dom().contains(n) {
        if sets is Some {
            lemma_tied_checked(db, n, each_sem(n, sets, wher, args, db));
        } else {
            lemma_tied_settled(db, n, each_sem(n, sets, wher, args, db));
        }
    }
}

proof fn lemma_update_tied(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Update { table, sets, wher }, args, db) matches Ok(w) ==> tied(w.0),
{
    if any_waits(args.subs) {
        lemma_each_tied(table, Some(sets), wher, args, db);
        return;
    }
    lemma_sem_update(table, sets, wher, args, db);
    if db.dom().contains(table) {
        if let Ok((pred, out)) = bind_update(db[table], table, sets, wher, args) {
            lemma_tied_checked(db, table, updated(db, table, pred, out));
        }
    }
}

proof fn lemma_delete_tied(table: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(SStmt::Delete { table, wher }, args, db) matches Ok(w) ==> tied(w.0),
{
    if any_waits(args.subs) {
        lemma_each_tied(table, None, wher, args, db);
        return;
    }
    lemma_sem_delete(table, wher, args, db);
    if db.dom().contains(table) {
        let cx = Cx { scope: scope_of(table, db[table].schema.cols), args, group: None, cols: Seq::empty() };
        if let Ok(w) = bind_cond(wher, cx, Seq::empty()) {
            lemma_tied_settled(db, table, deleted(db, table, w.e));
        }
    }
}

pub proof fn lemma_one_tied(q: SStmt, args: SArgs, db: SDb)
    requires
        db_wf(db),
        tied(db),
    ensures
        sem_one(q, args, db) matches Ok(w) ==> tied(w.0),
{
    match q {
        SStmt::Create { name, cols, cons } => lemma_create_ok(name, cols, cons, args, db),
        SStmt::Drop { name } => lemma_drop_ok(name, args, db),
        SStmt::CreateIndex { name, table, cols, uniq } => lemma_create_index_tied(name, table, cols, uniq, args, db),
        SStmt::DropIndex { name, table } => lemma_drop_index_tied(name, table, args, db),
        SStmt::AddColumn { table, word, col } => lemma_add_column_tied(table, word, col, args, db),
        SStmt::Alter { table, act } => lemma_alter_tied(table, act, args, db),
        SStmt::Insert { table, cols, rows } => lemma_insert_tied(table, cols, rows, args, db),
        SStmt::InsertSelect { table, cols, q } => lemma_insert_select_tied(table, cols, q, args, db),
        SStmt::Upsert { src, on } => lemma_upsert_tied(src, on, args, db),
        SStmt::Update { table, sets, wher } => lemma_update_tied(table, sets, wher, args, db),
        SStmt::Delete { table, wher } => lemma_delete_tied(table, wher, args, db),
        SStmt::Select(s) => lemma_sem_select(s, args, db),
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => lemma_sem_txn(args, db),
        SStmt::With { .. } | SStmt::IfNeeded { .. } | SStmt::Returning { .. } => {
            reveal(sem_one);
        },
    }
}

proof fn lemma_tied_idx(db: SDb, n: Name, idx: Seq<SIndex>)
    requires
        tied(db),
        db.dom().contains(n),
    ensures
        tied(with_idx(db, n, idx)),
{
    lemma_shape_self(db[n]);
    lemma_tied_insert(db, n, STable { schema: SSchema { idx, ..db[n].schema }, rows: db[n].rows });
}

pub proof fn lemma_tied_empty()
    ensures
        tied(Map::<Name, STable>::empty()),
{
    reveal(tied);
    reveal(refs_ok);
}

} // verus!
