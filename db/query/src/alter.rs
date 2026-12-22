//! ALTER TABLE .. ADD COLUMN on the map: the schema and every row are written again under the keys they have. The index entries stay:
//! they say nothing of a column that no index has.
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::at_table;
use crate::codec::*;
use crate::cursor::*;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::scan::lemma_scan_all;
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::slots::*;
use crate::sort::*;
use crate::store::*;
use crate::val::*;
use crate::pile::*;
use vstd::prelude::*;

verus! {

// ---- the table is well formed ----

proof fn lemma_check_more(cols: Seq<SCol>, r: SRow, d: SVal)
    requires
        cols.len() <= r.len(),
    ensures
        check_row(cols, r.push(d)) == check_row(cols, r),
    decreases cols.len(),
{
    if cols.len() > 0 {
        lemma_check_more(cols.drop_last(), r, d);
    }
}

/// A longer row says the same of the key and of each index.
proof fn lemma_row_same(sc: SSchema, c: SCol, r: SRow, d: SVal)
    requires
        schema_wf(sc),
        r.len() == sc.cols.len(),
    ensures
        key_of(more_cols(STable { schema: sc, rows: Seq::empty() }, c).schema, r.push(d)) == key_of(sc, r),
        key_of(sc, r.push(d)) == key_of(sc, r),
        forall|x: SIndex| sc.idx.contains(x) ==> #[trigger] ix_cols(x, r.push(d)) == ix_cols(x, r),
{
    assert(key_of(sc, r.push(d)) =~= key_of(sc, r));
    assert forall|x: SIndex| sc.idx.contains(x) implies #[trigger] ix_cols(x, r.push(d)) == ix_cols(x, r) by {
        let i = choose|i: int| 0 <= i < sc.idx.len() && sc.idx[i] == x;
        assert forall|k: int| 0 <= k < x.cols.len() implies r.push(d)[x.cols[k] as int] == r[x.cols[k] as int] by {
            assert(sc.idx[i].cols[k] < sc.cols.len());
        }
        assert(ix_cols(x, r.push(d)) =~= ix_cols(x, r));
    }
}

proof fn lemma_lit_ty(l: Lit<Name>, t: Ty)
    ensures
        lit_val(l, t) matches Ok(v) ==> v is Null || ty_of(v) == Some(t),
{
}

proof fn lemma_new_col(cols: Seq<SCol>, d: SColDef, c: SCol)
    requires
        new_col(cols, d) == Ok::<SCol, SqlErr>(c),
    ensures
        cols.len() < MAX_COLS,
        forall|i: int| 0 <= i < cols.len() ==> (#[trigger] cols[i]).name != c.name,
        c.default is Null || check_val(c, c.default) is Ok,
{
    let s = seq![d];
    assert(s.drop_last() =~= Seq::empty());
    assert(s.last() == d);
    reveal_with_fuel(defaults, 2);
    if let Some(e) = d.def {
        lemma_lit_ty(e.lit, d.ty);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_more_cols(t: STable, d: SColDef, c: SCol)
    requires
        table_wf(t),
        new_col(t.schema.cols, d) == Ok::<SCol, SqlErr>(c),
        can_fill(t, c),
    ensures
        table_wf(more_cols(t, c)),
{
    hide(new_col);
    let t2 = more_cols(t, c);
    let (sc, sc2) = (t.schema, t2.schema);
    lemma_new_col(sc.cols, d, c);
    assert(schema_wf(sc2)) by {
        assert forall|i: int, j: int| 0 <= i < j < sc2.cols.len() implies (#[trigger] sc2.cols[i]).name != (#[trigger] sc2.cols[j]).name by {
            assert(sc2.cols[i] == sc.cols[i]);
            if j < sc.cols.len() {
                assert(sc2.cols[j] == sc.cols[j]);
            }
        }
        assert forall|i: int| 0 <= i < sc2.pk.len() implies (#[trigger] sc2.pk[i]) < sc2.cols.len() && sc2.cols[sc2.pk[i] as int].not_null by {
            assert(sc.pk[i] < sc.cols.len() && sc.cols[sc.pk[i] as int].not_null);
        }
        assert forall|i: int| 0 <= i < sc2.checks.len() implies check_wf(#[trigger] sc2.checks[i], sc2.cols.len()) by {
            assert(check_wf(sc.checks[i], sc.cols.len()));
            crate::checks::lemma_below_more(sc.checks[i], sc.cols.len() as int);
        }
        assert forall|i: int, k: int| 0 <= i < sc2.idx.len() && 0 <= k < sc2.idx[i].cols.len() implies #[trigger] sc2.idx[i].cols[k]
            < sc2.cols.len() by {
            assert(sc.idx[i].cols[k] < sc.cols.len());
        }
    }
    assert forall|i: int| 0 <= i < t.rows.len() implies row_ok(sc2, #[trigger] t2.rows[i]) && key_of(sc2, t2.rows[i]) == key_of(sc, t.rows[i])
        && forall|x: SIndex| sc.idx.contains(x) ==> #[trigger] ix_cols(x, t2.rows[i]) == ix_cols(x, t.rows[i]) by {
        let r = t.rows[i];
        assert(row_ok(sc, r));
        assert(t2.rows[i] == r.push(c.default));
        lemma_check_more(sc.cols, r, c.default);
        assert(sc2.cols.drop_last() =~= sc.cols);
        crate::checks::lemma_checks_push(sc.checks, r, c.default);
        lemma_row_same(sc, c, r, c.default);
    }
    assert forall|i: int, j: int| 0 <= i < j < t2.rows.len() implies row_lt(key_of(sc2, #[trigger] t2.rows[i]), key_of(sc2, #[trigger] t2.rows[j])) by {
        assert(row_lt(key_of(sc, t.rows[i]), key_of(sc, t.rows[j])));
    }
    assert forall|k: int| 0 <= k < sc2.idx.len() implies uniq_rows(#[trigger] sc2.idx[k], t2.rows) by {
        let x = sc.idx[k];
        assert(uniq_rows(x, t.rows));
        assert(sc.idx.contains(x));
        assert forall|i: int, j: int| 0 <= i < j < t2.rows.len() implies !#[trigger] clash(x, t2.rows[i], t2.rows[j]) by {
            assert(!clash(x, t.rows[i], t.rows[j]));
            assert(ix_cols(x, t2.rows[i]) == ix_cols(x, t.rows[i]));
            assert(ix_cols(x, t2.rows[j]) == ix_cols(x, t.rows[j]));
        }
    }
}

// ---- the index entries ----

proof fn lemma_same_spot(n: Name, sc: SSchema, c: SCol, x: SIndex, r: SRow)
    requires
        schema_wf(sc),
        sc.idx.contains(x),
        r.len() == sc.cols.len(),
    ensures
        ix_spot(n, SSchema { cols: sc.cols.push(c), ..sc }, x, r.push(c.default)) == ix_spot(n, sc, x, r),
{
    let sc2 = SSchema { cols: sc.cols.push(c), ..sc };
    let r2 = r.push(c.default);
    lemma_row_same(sc, c, r, c.default);
    assert(ix_cols(x, r2) == ix_cols(x, r));
    assert(ix_vals(sc2, x, r2) == ix_cols(x, r2) + key_of(sc2, r2));
    assert(ix_vals(sc, x, r) == ix_cols(x, r) + key_of(sc, r));
}

#[verifier::spinoff_prover]
proof fn lemma_same_spots(db: SDb, n: Name, c: SCol)
    requires
        db_wf(db),
        db.dom().contains(n),
    ensures
        known_spots(db.insert(n, more_cols(db[n], c))) == known_spots(db),
{
    hide(ix_spot);
    hide(schema_wf);
    reveal(db_wf);
    reveal(stores);
    let d2 = db.insert(n, more_cols(db[n], c));
    let (t, t2) = (db[n], d2[n]);
    assert(table_wf(t));
    assert forall|s: Spot| ix_known(d2, s) == ix_known(db, s) by {
        if ix_known(d2, s) {
            let (a, x, r) = choose|a: Name, x: SIndex, r: SRow| #[trigger] ix_of(d2, a, x, r) && s == ix_spot(a, d2[a].schema, x, r);
            if a == n {
                let i = choose|i: int| 0 <= i < t2.rows.len() && t2.rows[i] == r;
                let q = t.rows[i];
                assert(row_ok(t.schema, q));
                lemma_same_spot(n, t.schema, c, x, q);
                assert(t.rows.contains(q));
                assert(ix_of(db, n, x, q));
            } else {
                assert(ix_of(db, a, x, r));
            }
        }
        if ix_known(db, s) {
            let (a, x, r) = choose|a: Name, x: SIndex, r: SRow| #[trigger] ix_of(db, a, x, r) && s == ix_spot(a, db[a].schema, x, r);
            if a == n {
                let i = choose|i: int| 0 <= i < t.rows.len() && t.rows[i] == r;
                assert(row_ok(t.schema, r));
                lemma_same_spot(n, t.schema, c, x, r);
                assert(t2.rows[i] == r.push(c.default));
                assert(t2.rows.contains(t2.rows[i]));
                assert(ix_of(d2, n, x, t2.rows[i]));
            } else {
                assert(ix_of(d2, a, x, r));
            }
        }
    }
    assert(known_spots(d2) =~= known_spots(db));
}

// ---- the map on the way ----

spec fn a_key(db: SDb, n: Name, b: Bytes) -> bool {
    exists|j: int| #[trigger] row_at(db, n, j) && b == key_at(db, n, j)
}

/// `w` is `m` with the schema and the first `i` rows of table `n` written again.
spec fn halfway(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb, n: Name, c: SCol, i: int) -> bool {
    &&& w.dom() == m.dom()
    &&& w[cat_key(n)] == enc_vals(schema_row(more_cols(db[n], c).schema))
    &&& forall|j: int| 0 <= j < i ==> w[key_at(db, n, j)] == enc_vals((#[trigger] db[n].rows[j]).push(c.default))
    &&& forall|b: Bytes| #[trigger] m.dom().contains(b) && b != cat_key(n) && !a_key(db, n, b) ==> w[b] == m[b]
}

proof fn lemma_not_cat(db: SDb, a: Name, j: int, n: Name)
    ensures
        key_at(db, a, j) != cat_key(n),
{
    lemma_cat_key(n);
    if key_at(db, a, j) == cat_key(n) {
        lemma_head_of(true, a, enc_vals(key_of(db[a].schema, db[a].rows[j])), false, n, Seq::empty());
    }
}

proof fn lemma_in_map(m: Map<Bytes, Bytes>, db: SDb)
    requires
        stores(m, db),
    ensures
        forall|n: Name| #[trigger] db.dom().contains(n) ==> has_entry(m, cat_key(n), enc_vals(schema_row(db[n].schema))),
        forall|n: Name, i: int| #[trigger] row_at(db, n, i) ==> has_entry(m, key_at(db, n, i), enc_vals(db[n].rows[i])),
{
    reveal(stores);
    lemma_parts(m);
    assert forall|n: Name| #[trigger] db.dom().contains(n) implies has_entry(m, cat_key(n), enc_vals(schema_row(db[n].schema))) by {
        assert(has_entry(part(m, 2), cat_key(n), enc_vals(schema_row(db[n].schema))));
    }
    assert forall|n: Name, i: int| #[trigger] row_at(db, n, i) implies has_entry(m, key_at(db, n, i), enc_vals(db[n].rows[i])) by {
        assert(has_entry(part(m, 2), key_at(db, n, i), enc_vals(db[n].rows[i])));
    }
}

proof fn lemma_half_start(m: Map<Bytes, Bytes>, db: SDb, n: Name, c: SCol)
    requires
        stores(m, db),
        db.dom().contains(n),
    ensures
        halfway(m, m.insert(cat_key(n), enc_vals(schema_row(more_cols(db[n], c).schema))), db, n, c, 0),
{
    lemma_in_map(m, db);
    let v = enc_vals(schema_row(more_cols(db[n], c).schema));
    assert(has_entry(m, cat_key(n), enc_vals(schema_row(db[n].schema))));
    assert(m.insert(cat_key(n), v).dom() =~= m.dom());
}

proof fn lemma_half_step(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb, n: Name, c: SCol, i: int)
    requires
        stores(m, db),
        db.dom().contains(n),
        halfway(m, w, db, n, c, i),
        0 <= i < db[n].rows.len(),
    ensures
        halfway(m, w.insert(key_at(db, n, i), enc_vals(db[n].rows[i].push(c.default))), db, n, c, i + 1),
{
    reveal(db_wf);
    reveal(stores);
    lemma_in_map(m, db);
    let k = key_at(db, n, i);
    let w2 = w.insert(k, enc_vals(db[n].rows[i].push(c.default)));
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(row_at(db, n, i));
    assert(w2.dom() =~= m.dom());
    lemma_not_cat(db, n, i, n);
    assert(table_wf(db[n]));
    assert forall|j: int| 0 <= j < i + 1 implies w2[key_at(db, n, j)] == enc_vals((#[trigger] rs[j]).push(c.default)) by {
        if j < i {
            assert(row_lt(key_of(sc, rs[j]), key_of(sc, rs[i])));
            lemma_row_key_cmp(n, key_of(sc, rs[j]), key_of(sc, rs[i]));
            lemma_row_eq(key_of(sc, rs[j]), key_of(sc, rs[i]));
        }
    }
    assert(a_key(db, n, k));
}

#[verifier::spinoff_prover]
proof fn lemma_half_end(m: Map<Bytes, Bytes>, w: Map<Bytes, Bytes>, db: SDb, n: Name, d: SColDef, c: SCol)
    requires
        stores(m, db),
        db.dom().contains(n),
        new_col(db[n].schema.cols, d) == Ok::<SCol, SqlErr>(c),
        can_fill(db[n], c),
        halfway(m, w, db, n, c, db[n].rows.len() as int),
    ensures
        stores(w, db.insert(n, more_cols(db[n], c))),
{
    hide(table_wf);
    hide(schema_row);
    reveal(db_wf);
    reveal(stores);
    let d2 = db.insert(n, more_cols(db[n], c));
    let (t, t2) = (db[n], d2[n]);
    assert(table_wf(t));
    lemma_more_cols(t, d, c);
    lemma_in_map(m, db);
    lemma_parts(m);
    lemma_parts(w);
    lemma_same_spots(db, n, c);
    lemma_tags(n, Seq::empty());
    let (m2, w2) = (part(m, 2), part(w, 2));
    assert forall|j: int| 0 <= j < t.rows.len() implies key_of(t2.schema, t2.rows[j]) == key_of(t.schema, #[trigger] t.rows[j]) by {
        assert(schema_wf(t.schema) && row_ok(t.schema, t.rows[j])) by {
            reveal(table_wf);
        }
        lemma_row_same(t.schema, c, t.rows[j], c.default);
    }
    assert forall|a: Name, i: int| #[trigger] row_at(db, a, i) implies key_at(d2, a, i) == key_at(db, a, i) && row_at(d2, a, i) by {
        if a == n {
            assert(t.rows[i] == db[n].rows[i]);
        }
    }
    // Rows and schemas have the tag 2.
    assert(part(w, 1) =~= part(m, 1)) by {
        assert forall|b: Bytes| part(m, 1).dom().contains(b) implies #[trigger] w[b] == m[b] by {
            assert(m.dom().contains(b));
            assert(b[0] == 1);
            if a_key(db, n, b) {
                let j = choose|j: int| #[trigger] row_at(db, n, j) && b == key_at(db, n, j);
                lemma_tags(n, enc_vals(key_of(t.schema, t.rows[j])));
            }
        }
    }
    assert forall|b: Bytes| #[trigger] w2.dom().contains(b) <==> m2.dom().contains(b) by {
    }
    assert(db_wf(d2)) by {
        assert forall|a: Name| #[trigger] d2.dom().contains(a) implies table_wf(d2[a]) && a.len() <= MAX_NAME by {
            assert(db.dom().contains(a));
        }
    }
    assert forall|a: Name| #[trigger] d2.dom().contains(a) implies has_entry(w2, cat_key(a), enc_vals(schema_row(d2[a].schema))) by {
        assert(db.dom().contains(a));
        assert(has_entry(m2, cat_key(a), enc_vals(schema_row(db[a].schema))));
        assert(w2.dom().contains(cat_key(a)));
        if a != n {
            if cat_key(a) == cat_key(n) {
                lemma_cat_key(a);
                lemma_cat_key(n);
                lemma_head_of(false, a, Seq::empty(), false, n, Seq::empty());
            }
            if a_key(db, n, cat_key(a)) {
                let j = choose|j: int| #[trigger] row_at(db, n, j) && cat_key(a) == key_at(db, n, j);
                lemma_not_cat(db, n, j, a);
            }
            assert(m.dom().contains(cat_key(a)));
        }
    }
    assert forall|a: Name, i: int| #[trigger] row_at(d2, a, i) implies has_entry(w2, key_at(d2, a, i), enc_vals(d2[a].rows[i])) by {
        assert(row_at(db, a, i));
        let b = key_at(db, a, i);
        assert(has_entry(m2, b, enc_vals(db[a].rows[i])));
        assert(w2.dom().contains(b));
        if a == n {
            assert(t2.rows[i] == t.rows[i].push(c.default));
        } else {
            lemma_not_cat(db, a, i, n);
            if a_key(db, n, b) {
                let j = choose|j: int| #[trigger] row_at(db, n, j) && b == key_at(db, n, j);
                lemma_head_of(true, a, enc_vals(key_of(db[a].schema, db[a].rows[i])), true, n, enc_vals(key_of(t.schema, t.rows[j])));
            }
            assert(m.dom().contains(b));
        }
    }
    assert forall|b: Bytes| #[trigger] w2.dom().contains(b) implies known_key(d2, b) by {
        assert(m2.dom().contains(b));
        assert(known_key(db, b));
        if exists|a: Name| #[trigger] db.dom().contains(a) && b == cat_key(a) {
            let a = choose|a: Name| #[trigger] db.dom().contains(a) && b == cat_key(a);
            assert(d2.dom().contains(a));
        } else {
            let (a, i) = choose|a: Name, i: int| #[trigger] row_at(db, a, i) && b == key_at(db, a, i);
            assert(row_at(d2, a, i) && b == key_at(d2, a, i));
        }
    }
    assert forall|b: Bytes| #[trigger] w.dom().contains(b) implies b.len() > 0 && (b[0] == 2 || b[0] == 1) by {
        assert(m.dom().contains(b));
    }
}

// ---- code ----

/// All rows of the table.
pub fn read_rows<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, Ghost(sc): Ghost<SSchema>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Pile<Row>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        at_table(db, n, sc, hd@),
    ensures
        spent(old(m).work(), final(m).work(), Cost { reads: db[n].rows.len() + 1, ..free_of_charge() }, db[n].rows.len(), r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(rs) => ready(*final(m), db) && final(m).view() == old(m).view() && rows(rs@) == db[n].rows && wide(rs@, sc.cols.len()),
            Err(_) => broken(*final(m)),
        },
{
    hide(scan_at);
    let ghost rs = db[n].rows;
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    let mut cur = Cursor::new(copy_bytes(hd.as_slice()), cap_exec(hd.as_slice()));
    let mut out: Pile<Row> = Pile::new();
    proof {
        lemma_scan_all(db, n);
    }
    loop
        invariant_except_break
            m.work().reads == b0.reads + out@.len(),
            scan_at(db, n, cur.at(), out@.len() as int),
        invariant
            b0 == old(m).work(),
            m.work().writes == b0.writes,
            m.work().cmps == b0.cmps,
            m.work().held == b0.held + out@.len(),
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + out@.len()),
            ready(*m, db),
            db_wf(db),
            m.base() == old(m).base(),
            m.view() == view0,
            at_table(db, n, sc, hd@),
            rs == db[n].rows,
            out@.len() <= rs.len(),
            wide(out@, sc.cols.len()),
            cur.good(view0),
            cur.to() == cap(hd@),
            forall|i: int| 0 <= i < out@.len() ==> vals((#[trigger] out@[i])@) == rs[i],
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            out@.len() == rs.len(),
            m.work().reads == b0.reads + rs.len() + 1,
            forall|i: int| 0 <= i < out@.len() ==> vals((#[trigger] out@[i])@) == rs[i],
        decreases rs.len() - out@.len(),
    {
        let ghost i = out@.len() as int;
        match next_row(m, hd, &mut cur, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => break,
            Ok(Some((_, r))) => {
                let Tracked(mut place) = m.take(Ghost(1));
                out.push(r, Tracked(&mut place));
            },
        }
    }
    assert(rows(out@) =~= rs);
    Ok(out)
}

/// Gives the table the column `c`, which `sem::new_col` makes of `d`, or says that its rows cannot have it.
#[verifier::spinoff_prover]
pub fn add_column<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, c: Col, Ghost(d): Ghost<SColDef>, Ghost(db): Ghost<SDb>) -> (r:
    Result<bool, M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, name@, sc@, head(true, name@)),
        new_col(sc@.cols, d) == Ok::<SCol, SqlErr>(c@),
    ensures
        spent(old(m).work(), final(m).work(), alter_cost(db[name@]), 0, r is Ok),
        final(m).base() == old(m).base(),
        match r {
            Ok(true) => can_fill(db[name@], c@) && ready(*final(m), db.insert(name@, more_cols(db[name@], c@))),
            Ok(false) => !can_fill(db[name@], c@) && ready(*final(m), db) && final(m).view() == old(m).view(),
            Err(_) => broken(*final(m)),
        },
{
    hide(halfway);
    hide(new_col);
    hide(schema_wf);
    hide(row_ok);
    let ghost n = name@;
    let ghost view0 = m.view();
    let ghost b0 = m.work();
    let ghost sc1 = sc@;
    let hd = head_exec(true, name);
    let rs = match read_rows(m, &hd, Ghost(sc@), Ghost(n), Ghost(db)) {
        Ok(rs) => rs,
        Err(e) => return Err(e),
    };
    assert(rs@.len() == rows(rs@).len());
    if rs.len() > 0 && c.not_null && matches!(c.default, Val::Null) {
        m.give(rs.free());
        return Ok(false);
    }
    let default = c.default.copy();
    let mut sc = sc;
    let ghost own = sc.cols@;
    sc.cols.push(c);
    proof {
        assert(db_wf(db)) by {
            reveal(stores);
        }
        assert(table_wf(db[n])) by {
            reveal(db_wf);
        }
        lemma_more_cols(db[n], d, c@);
        assert(sc@.cols =~= sc1.cols.push(c@));
        assert(sc@ == more_cols(db[n], c@).schema);
        lemma_half_start(view0, db, n, c@);
    }
    let key = head_exec(false, name);
    let val = encode_schema(&sc);
    sc.cols.pop();  // the rows are still without it
    assert(sc.cols@ =~= own);
    match m.put(key.as_slice(), val.as_slice()) {
        Ok(_) => {},
        Err(e) => return Err(e),
    }
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs@.len(),
            m.inv(),
            !m.failed(),
            m.base() == old(m).base(),
            n == name@,
            can_fill(db[n], c@),
            stores(view0, db),
            db.dom().contains(n),
            db[n].schema == sc@,
            schema_wf(sc@),
            hd@ == head(true, n),
            rows(rs@) == db[n].rows,
            wide(rs@, sc@.cols.len()),
            default@ == c@.default,
            halfway(view0, m.view(), db, n, c@, i as int),
            b0 == old(m).work(),
            b0.reads <= m.work().reads <= b0.reads + rs@.len() + 1,
            b0.writes <= m.work().writes <= b0.writes + 1 + i,
            m.work().cmps == b0.cmps,
            rs@.len() == db[n].rows.len(),
            m.work().held == b0.held + rs@.len(),
            b0.peak <= m.work().peak <= most(b0.peak, b0.held + rs@.len()),
        decreases rs@.len() - i,
    {
        let r = rs.at(i);
        let ghost x = db[n].rows[i as int];
        assert(vals(r@) == x);
        assert(r@.len() == sc@.cols.len());
        let key = row_key_exec(&hd, &sc, r, Ghost(n));
        let mut val = encode(r);
        push_val(&mut val, &default);
        proof {
            let one = seq![default@];
            lemma_enc_vals_add(x, one);
            assert(one.skip(1) =~= Seq::empty());
            reveal_with_fuel(enc_vals, 2);
            assert(enc_vals(one) =~= enc_val(default@));
            assert(x + one =~= x.push(default@));
            lemma_half_step(view0, m.view(), db, n, c@, i as int);
        }
        match m.put(key.as_slice(), val.as_slice()) {
            Ok(_) => {},
            Err(e) => return Err(e),
        }
        i += 1;
    }
    proof {
        lemma_half_end(view0, m.view(), db, n, d, c@);
    }
    m.give(rs.free());
    Ok(true)
}

} // verus!
