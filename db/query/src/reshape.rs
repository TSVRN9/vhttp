//! ALTER TABLE .. RENAME and DROP COLUMN on the map (`sem::alter_sem`). A new name for a column is a new schema. The name of a table is in each
//! of its keys, and a column that goes is in each row, so for these the table is written anew.
use crate::ast::*;
use crate::change::*;
use crate::checks::*;
use crate::links::*;
#[cfg(verus_only)]
use crate::codec::*;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::entries::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::lex::same;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
#[cfg(verus_only)]
use crate::exec::lemma_db_insert;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::store::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

// ---- columns by name ----

pub proof fn lemma_col_pos(cols: Seq<SCol>, n: Name)
    ensures
        0 <= col_pos(cols, n) <= cols.len(),
        col_pos(cols, n) < cols.len() ==> cols[col_pos(cols, n)].name == n,
        forall|i: int| 0 <= i < col_pos(cols, n) ==> (#[trigger] cols[i]).name != n,
    decreases cols.len(),
{
    if cols.len() > 0 && cols[0].name != n {
        lemma_col_pos(cols.skip(1), n);
        assert forall|i: int| 0 <= i < col_pos(cols, n) implies (#[trigger] cols[i]).name != n by {
            if i > 0 {
                assert(cols.skip(1)[i - 1] == cols[i]);
            }
        }
    }
}

fn col_pos_exec(cols: &Vec<Col>, n: &Vec<u8>) -> (r: usize)
    ensures
        r == col_pos(colsv(cols@), n@),
        r <= cols@.len(),
{
    let ghost w = colsv(cols@);
    let mut i = 0;
    proof {
        lemma_col_pos(w, n@);
    }
    while i < cols.len()
        invariant
            i <= cols@.len(),
            w == colsv(cols@),
            forall|j: int| 0 <= j < i ==> (#[trigger] w[j]).name != n@,
            0 <= col_pos(w, n@) <= w.len(),
            col_pos(w, n@) < w.len() ==> w[col_pos(w, n@)].name == n@,
            forall|j: int| 0 <= j < col_pos(w, n@) ==> (#[trigger] w[j]).name != n@,
        decreases cols@.len() - i,
    {
        assert(w[i as int].name == cols@[i as int].name@);
        if same(cols[i].name.as_slice(), n.as_slice()) {
            return i;
        }
        i += 1;
    }
    i
}

// ---- a column less ----

/// `x` is what is left of an index of `idx`, one before the `n`-th.
spec fn is_left_of(idx: Seq<SIndex>, n: int, x: SIndex, p: int) -> bool {
    exists|k: int| 0 <= k < n && !(#[trigger] idx[k]).cols.contains(p as usize) && x == (SIndex { cols: less_col(idx[k].cols, p), ..idx[k] })
}

proof fn lemma_less_idx(idx: Seq<SIndex>, n: nat, p: int)
    requires
        idx_wf(idx, n),
        0 <= p < n <= MAX_COLS,
    ensures
        idx_wf(less_idx(idx, p), (n - 1) as nat),
        less_idx(idx, p).len() <= idx.len(),
        forall|i: int| 0 <= i < less_idx(idx, p).len() ==> is_left_of(idx, idx.len() as int, #[trigger] less_idx(idx, p)[i], p),
    decreases idx.len(),
{
    let l = less_idx(idx, p);
    if idx.len() > 0 {
        let d = idx.drop_last();
        let x = idx.last();
        let m = less_idx(d, p);
        assert(x == idx[idx.len() - 1]);
        assert(idx_wf(d, n)) by {
            assert forall|i: int, k: int| 0 <= i < d.len() && 0 <= k < d[i].cols.len() implies #[trigger] d[i].cols[k] < n by {
                assert(idx[i].cols[k] < n);
            }
        }
        lemma_less_idx(d, n, p);
        assert forall|i: int| 0 <= i < l.len() implies is_left_of(idx, idx.len() as int, #[trigger] l[i], p) by {
            if i < m.len() {
                assert(l[i] == m[i]);
                let k = choose|k: int| 0 <= k < d.len() && !(#[trigger] d[k]).cols.contains(p as usize) && m[i] == (SIndex {
                    cols: less_col(d[k].cols, p),
                    ..d[k]
                });
                assert(idx[k] == d[k]);
            } else {
                assert(!idx[idx.len() - 1].cols.contains(p as usize));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < l.len() implies (#[trigger] l[i]).name != (#[trigger] l[j]).name by {
            assert(l[i] == m[i]);
            if j < m.len() {
                assert(l[j] == m[j]);
            } else {
                assert(is_left_of(d, d.len() as int, m[i], p));
                let k = choose|k: int| 0 <= k < d.len() && !(#[trigger] d[k]).cols.contains(p as usize) && m[i] == (SIndex {
                    cols: less_col(d[k].cols, p),
                    ..d[k]
                });
                assert(idx[k] == d[k]);
            }
        }
        assert forall|i: int, k: int| 0 <= i < l.len() && 0 <= k < l[i].cols.len() implies #[trigger] l[i].cols[k] < n - 1 by {
            if i < m.len() {
                assert(l[i] == m[i]);
                assert(m[i].cols[k] < n - 1);
            } else {
                assert(idx[idx.len() - 1].cols[k] < n);
                assert(x.cols[k] != p);
            }
        }
        assert forall|i: int| 0 <= i < l.len() implies (#[trigger] l[i]).name.len() <= MAX_NAME && 0 < l[i].cols.len() <= MAX_COLS by {
            if i < m.len() {
                assert(l[i] == m[i]);
            }
        }
    }
}

proof fn lemma_check_each(cols: Seq<SCol>, r: SRow)
    ensures
        check_row(cols, r) is Ok <==> forall|i: int| 0 <= i < cols.len() ==> check_val(#[trigger] cols[i], r[i]) is Ok,
    decreases cols.len(),
{
    if cols.len() > 0 {
        let d = cols.drop_last();
        lemma_check_each(d, r);
        if check_row(cols, r) is Ok {
            assert forall|i: int| 0 <= i < cols.len() implies check_val(#[trigger] cols[i], r[i]) is Ok by {
                if i < d.len() {
                    assert(d[i] == cols[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < cols.len() ==> check_val(#[trigger] cols[i], r[i]) is Ok {
            assert forall|i: int| 0 <= i < d.len() implies check_val(#[trigger] d[i], r[i]) is Ok by {
                assert(d[i] == cols[i]);
            }
            assert(cols[cols.len() - 1] == cols.last());
        }
    }
}

/// The values in the columns `cs` do not change when another column goes.
proof fn lemma_same_vals(cs: Seq<usize>, r: SRow, p: int)
    requires
        0 <= p < r.len() <= MAX_COLS,
        !cs.contains(p as usize),
        forall|k: int| 0 <= k < cs.len() ==> #[trigger] cs[k] < r.len(),
    ensures
        less_col(cs, p).map_values(|c: usize| r.remove(p)[c as int]) == cs.map_values(|c: usize| r[c as int]),
{
    let a = less_col(cs, p).map_values(|c: usize| r.remove(p)[c as int]);
    let b = cs.map_values(|c: usize| r[c as int]);
    assert forall|k: int| 0 <= k < cs.len() implies a[k] == b[k] by {
        assert(cs[k] != p);
    }
    assert(a =~= b);
}

proof fn lemma_less_schema(sc: SSchema, p: int)
    requires
        schema_wf(sc),
        0 <= p < sc.cols.len(),
        !sc.pk.contains(p as usize),
        !linked(sc.links, p as usize),
    ensures
        schema_wf(less_cols(STable { schema: sc, rows: Seq::empty() }, p).schema),
{
    let s2 = less_cols(STable { schema: sc, rows: Seq::empty() }, p).schema;
    lemma_less_idx(sc.idx, sc.cols.len(), p);
    assert forall|i: int, j: int| 0 <= i < j < s2.cols.len() implies (#[trigger] s2.cols[i]).name != (#[trigger] s2.cols[j]).name by {
        let (a, b) = (if i < p { i } else { i + 1 }, if j < p { j } else { j + 1 });
        assert(sc.cols[a].name != sc.cols[b].name);
    }
    assert forall|i: int| 0 <= i < s2.pk.len() implies (#[trigger] s2.pk[i]) < s2.cols.len() && s2.cols[s2.pk[i] as int].not_null by {
        assert(sc.pk[i] < sc.cols.len() && sc.cols[sc.pk[i] as int].not_null);
        assert(sc.pk[i] != p);
    }
    assert forall|i: int, j: int| 0 <= i < j < s2.pk.len() implies #[trigger] s2.pk[i] != #[trigger] s2.pk[j] by {
        assert(sc.pk[i] != sc.pk[j] && sc.pk[i] != p && sc.pk[j] != p);
    }
    lemma_less_checks_wf(sc.checks, sc.cols.len(), p);
    assert forall|i: int| 0 <= i < s2.links.len() implies 0 < (#[trigger] s2.links[i]).cols.len() <= MAX_COLS by {
        assert(sc.links[i].cols.len() > 0);
    }
    assert forall|i: int, k: int| 0 <= i < s2.links.len() && 0 <= k < s2.links[i].cols.len() implies #[trigger] s2.links[i].cols[k] < s2.cols.len() by {
        assert(!sc.links[i].cols.contains(p as usize));
        assert(sc.links[i].cols[k] != p as usize && sc.links[i].cols[k] < sc.cols.len());
    }
    // the key is a column that stays
    assert(sc.pk[0] < sc.cols.len() && sc.pk[0] != p);
    lemma_few(sc.pk, sc.cols.len(), p);
}

/// Different numbers below `n` that are not `p` are fewer than `n`.
proof fn lemma_few(cs: Seq<usize>, n: nat, p: int)
    requires
        0 <= p < n,
        !cs.contains(p as usize),
        n <= usize::MAX,
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < n,
        forall|i: int, j: int| 0 <= i < j < cs.len() ==> #[trigger] cs[i] != #[trigger] cs[j],
    ensures
        cs.len() < n,
{
    let all = Seq::new(n, |i: int| i as usize).to_set();
    let own = cs.to_set();
    cs.unique_seq_to_set();
    let s = Seq::new(n, |i: int| i as usize);
    s.unique_seq_to_set();
    assert(own.subset_of(all.remove(p as usize))) by {
        assert forall|c: usize| own.contains(c) implies all.remove(p as usize).contains(c) by {
            let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c;
            assert(cs[i] < n);
            assert(s[c as int] == c);
        }
    }
    assert(all.contains(p as usize)) by {
        assert(s[p] == p as usize);
    }
    vstd::set_lib::lemma_len_subset(own, all.remove(p as usize));
}

#[verifier::spinoff_prover]
proof fn lemma_less_cols(t: STable, p: int)
    requires
        table_wf(t),
        0 <= p < t.schema.cols.len(),
        !t.schema.pk.contains(p as usize),
        !linked(t.schema.links, p as usize),
    ensures
        table_wf(less_cols(t, p)),
        less_cols(t, p).schema.idx.len() <= t.schema.idx.len(),
{
    let t2 = less_cols(t, p);
    let (sc, s2) = (t.schema, t2.schema);
    lemma_less_schema(sc, p);
    lemma_less_idx(sc.idx, sc.cols.len(), p);
    assert forall|i: int| 0 <= i < t.rows.len() implies row_ok(s2, #[trigger] t2.rows[i]) && key_of(s2, t2.rows[i]) == key_of(sc, t.rows[i]) by {
        let r = t.rows[i];
        assert(row_ok(sc, r));
        lemma_check_each(sc.cols, r);
        lemma_check_each(s2.cols, r.remove(p));
        assert forall|j: int| 0 <= j < s2.cols.len() implies check_val(#[trigger] s2.cols[j], r.remove(p)[j]) is Ok by {
            let a = if j < p { j } else { j + 1 };
            assert(check_val(sc.cols[a], r[a]) is Ok);
        }
        lemma_same_vals(sc.pk, r, p);
        lemma_less_checks(sc.checks, r, p);
    }
    assert forall|i: int, j: int| 0 <= i < j < t2.rows.len() implies row_lt(key_of(s2, #[trigger] t2.rows[i]), key_of(s2, #[trigger] t2.rows[j])) by {
        assert(row_lt(key_of(sc, t.rows[i]), key_of(sc, t.rows[j])));
    }
    assert forall|k: int| 0 <= k < s2.idx.len() implies uniq_rows(#[trigger] s2.idx[k], t2.rows) by {
        let y = s2.idx[k];
        assert(is_left_of(sc.idx, sc.idx.len() as int, y, p));
        let q = choose|q: int| 0 <= q < sc.idx.len() && !(#[trigger] sc.idx[q]).cols.contains(p as usize) && y == (SIndex {
            cols: less_col(sc.idx[q].cols, p),
            ..sc.idx[q]
        });
        let x = sc.idx[q];
        assert(uniq_rows(x, t.rows));
        assert forall|c: int| 0 <= c < x.cols.len() implies #[trigger] x.cols[c] < sc.cols.len() by {
            assert(sc.idx[q].cols[c] < sc.cols.len());
        }
        assert forall|i: int, j: int| 0 <= i < j < t2.rows.len() implies !#[trigger] clash(y, t2.rows[i], t2.rows[j]) by {
            assert(!clash(x, t.rows[i], t.rows[j]));
            assert(row_ok(sc, t.rows[i]) && row_ok(sc, t.rows[j]));
            lemma_same_vals(x.cols, t.rows[i], p);
            lemma_same_vals(x.cols, t.rows[j], p);
        }
    }
}

// ---- a column by another name ----

proof fn lemma_col_named(t: STable, p: int, n: Name)
    requires
        table_wf(t),
        0 <= p < t.schema.cols.len(),
        col_pos(t.schema.cols, n) >= t.schema.cols.len(),
    ensures
        table_wf(col_named(t, p, n)),
{
    let t2 = col_named(t, p, n);
    let (sc, s2) = (t.schema, t2.schema);
    lemma_col_pos(sc.cols, n);
    assert forall|i: int, j: int| 0 <= i < j < s2.cols.len() implies (#[trigger] s2.cols[i]).name != (#[trigger] s2.cols[j]).name by {
        assert(sc.cols[i].name != sc.cols[j].name);
        assert(sc.cols[i].name != n && sc.cols[j].name != n);
    }
    assert forall|i: int| 0 <= i < s2.pk.len() implies (#[trigger] s2.pk[i]) < s2.cols.len() && s2.cols[s2.pk[i] as int].not_null by {
        assert(sc.pk[i] < sc.cols.len() && sc.cols[sc.pk[i] as int].not_null);
    }
    assert forall|i: int| 0 <= i < t.rows.len() implies row_ok(s2, #[trigger] t.rows[i]) by {
        let r = t.rows[i];
        assert(row_ok(sc, r));
        lemma_check_each(sc.cols, r);
        lemma_check_each(s2.cols, r);
        assert forall|j: int| 0 <= j < s2.cols.len() implies check_val(#[trigger] s2.cols[j], r[j]) is Ok by {
            assert(check_val(sc.cols[j], r[j]) is Ok);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.rows.len() implies row_lt(key_of(s2, #[trigger] t.rows[i]), key_of(s2, #[trigger] t.rows[j])) by {
        assert(row_lt(key_of(sc, t.rows[i]), key_of(sc, t.rows[j])));
    }
}

/// What ALTER TABLE gives is well formed.
pub proof fn lemma_alter_ok(table: Name, act: SAlter, db: SDb)
    requires
        db_wf(db),
    ensures
        alter_sem(table, act, db) matches Ok(d) ==> db_wf(d),
{
    hide(table_wf);
    hide(less_cols);
    hide(col_named);
    reveal(db_wf);
    reveal(stores);
    reveal(alter_sem);
    if db.dom().contains(table) {
        let t = db[table];
        assert(table_wf(t) && table.len() <= MAX_NAME);
        assert(schema_wf(t.schema)) by {
            reveal(table_wf);
        }
        match act {
            SAlter::RenameTable(n) => if n.len() <= MAX_NAME {
                assert(db_wf(db.remove(table))) by {
                    assert forall|x: Name| #[trigger] db.remove(table).dom().contains(x) implies table_wf(db.remove(table)[x]) && x.len() <= MAX_NAME by {
                        assert(db.dom().contains(x));
                    }
                }
                lemma_db_insert(db.remove(table), n, t);
            },
            SAlter::RenameColumn { word, from, to } => {
                lemma_col_pos(t.schema.cols, from);
                if col_pos(t.schema.cols, from) < t.schema.cols.len() && col_pos(t.schema.cols, to) >= t.schema.cols.len() {
                    lemma_col_named(t, col_pos(t.schema.cols, from), to);
                    lemma_db_insert(db, table, col_named(t, col_pos(t.schema.cols, from), to));
                }
            },
            SAlter::DropColumn { word, col } => {
                let p = col_pos(t.schema.cols, col);
                lemma_col_pos(t.schema.cols, col);
                if p < t.schema.cols.len() && !t.schema.pk.contains(p as usize) && !linked(t.schema.links, p as usize) {
                    lemma_less_cols(t, p);
                    lemma_db_insert(db, table, less_cols(t, p));
                }
            },
        }
    }
}

// ---- a table written anew ----

/// A table is its rows put into an empty one.
proof fn lemma_refill(sc: SSchema, rs: Seq<SRow>)
    requires
        table_wf(tbl(sc, rs)),
    ensures
        fresh(sc, Seq::empty(), rs),
        grow(sc, Seq::empty(), rs) == rs,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let d = rs.drop_last();
        lemma_wf_part(sc, rs);
        lemma_refill(sc, d);
        assert(rs.last() == rs[rs.len() - 1]);
        assert(row_ok(sc, rs[rs.len() - 1]));
        lemma_push_wf(sc, d, rs.last());
        assert(d.push(rs.last()) =~= rs);
    } else {
        assert(rs =~= Seq::empty());
    }
}

/// The table `old` goes, and the rows `rs` come as the table `new`.
#[verifier::spinoff_prover]
fn rebuild<M: OrderedMap>(m: &mut Meter<M>, old_name: &Vec<u8>, new: &Vec<u8>, sc: &Schema, sc2: &Schema, rs: &Vec<Row>, Ghost(db): Ghost<SDb>) -> (r:
    Result<(), M::Error>)
    requires
        ready(*old(m), db),
        at_table(db, old_name@, sc@, head(true, old_name@)),
        table_wf(tbl(sc2@, rows(rs@))),
        new@.len() <= MAX_NAME,
        new@ == old_name@ || !db.dom().contains(new@),
        sc2@.idx.len() <= sc@.idx.len(),
        rs@.len() == db[old_name@].rows.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let e = rs@.len() * (1 + sc@.idx.len());
            spent(old(m).work(), final(m).work(), Cost { reads: 2 * e + 1, writes: 2 * e + 2, cmps: 0, peak: 1 }, 0, r is Ok)
        }),
        match r {
            Ok(_) => ready(*final(m), db.remove(old_name@).insert(new@, tbl(sc2@, rows(rs@)))),
            Err(_) => broken(*final(m)),
        },
{
    hide(schema_wf);
    hide(fresh);
    hide(grow);
    hide(row_ok);
    let ghost t2 = tbl(sc2@, rows(rs@));
    let ghost n = new@;
    proof {
        let (a, b, k) = (sc@.idx.len(), sc2@.idx.len(), rs@.len());
        assert(k * b <= k * (1 + a) && k * (1 + b) <= k * (1 + a)) by (nonlinear_arith)
            requires
                b <= a,
                k >= 0,
        ;
        lemma_refill(sc2@, rows(rs@));
    }
    drop_rows(m, old_name, sc, Ghost(db))?;
    let ghost d1 = db.remove(old_name@);
    create_table(m, new, sc2, Ghost(d1))?;
    let ghost d2 = d1.insert(n, STable { schema: sc2@, rows: Seq::empty() });
    let hd = head_exec(true, new);
    proof {
        assert(db_wf(d2)) by {
            reveal(stores);
        }
        assert(with_rows(d2, n, Seq::empty()) =~= d2);
        assert(wide(rs@, sc2@.cols.len())) by {
            assert forall|i: int| 0 <= i < rs@.len() implies (#[trigger] rs@[i])@.len() == sc2@.cols.len() by {
                reveal(row_ok);
                assert(row_ok(sc2@, rows(rs@)[i]));
            }
        }
    }
    put_rows(m, &hd, sc2, rs, Ghost(n), Ghost(d2), Ghost(Seq::empty()))?;
    assert(with_rows(d2, n, t2.rows) =~= d1.insert(n, t2));
    Ok(())
}

// ---- code ----

fn copy_col(c: &Col) -> (r: Col)
    ensures
        r@ == c@,
{
    Col { name: copy_bytes(c.name.as_slice()), ty: c.ty, not_null: c.not_null, default: c.default.copy() }
}

fn copy_cols(cs: &Vec<usize>) -> (r: Vec<usize>)
    ensures
        r@ == cs@,
{
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            out@ == cs@.take(i as int),
        decreases cs@.len() - i,
    {
        out.push(cs[i]);
        assert(out@ =~= cs@.take(i + 1));
        i += 1;
    }
    assert(out@ =~= cs@);
    out
}

pub fn copy_schema(sc: &Schema) -> (r: Schema)
    ensures
        r@ == sc@,
{
    let mut cols: Vec<Col> = Vec::new();
    while cols.len() < sc.cols.len()
        invariant
            cols@.len() <= sc.cols@.len(),
            forall|j: int| 0 <= j < cols@.len() ==> (#[trigger] cols@[j])@ == sc.cols@[j]@,
        decreases sc.cols@.len() - cols@.len(),
    {
        let i = cols.len();
        cols.push(copy_col(&sc.cols[i]));
    }
    let mut idx: Vec<Index> = Vec::new();
    while idx.len() < sc.idx.len()
        invariant
            idx@.len() <= sc.idx@.len(),
            forall|j: int| 0 <= j < idx@.len() ==> (#[trigger] idx@[j])@ == sc.idx@[j]@,
        decreases sc.idx@.len() - idx@.len(),
    {
        let x = &sc.idx[idx.len()];
        idx.push(Index { name: copy_bytes(x.name.as_slice()), cols: copy_cols(&x.cols), uniq: x.uniq });
    }
    let mut checks: Vec<CExpr> = Vec::new();
    while checks.len() < sc.checks.len()
        invariant
            checks@.len() <= sc.checks@.len(),
            forall|j: int| 0 <= j < checks@.len() ==> crate::eval::rv(#[trigger] checks@[j]) == crate::eval::rv(sc.checks@[j]),
        decreases sc.checks@.len() - checks@.len(),
    {
        let i = checks.len();
        checks.push(crate::dml::copy_expr(&sc.checks[i]));
    }
    let mut links: Vec<Link> = Vec::new();
    while links.len() < sc.links.len()
        invariant
            links@.len() <= sc.links@.len(),
            forall|j: int| 0 <= j < links@.len() ==> (#[trigger] links@[j])@ == sc.links@[j]@,
        decreases sc.links@.len() - links@.len(),
    {
        let l = &sc.links[links.len()];
        links.push(Link { table: copy_bytes(l.table.as_slice()), cols: copy_cols(&l.cols), act: l.act });
    }
    let r = Schema { cols, pk: copy_cols(&sc.pk), idx, checks, links, kids: copy_names(&sc.kids) };
    assert(r@.cols =~= sc@.cols);
    assert(r@.idx =~= sc@.idx);
    assert(r@.checks =~= sc@.checks);
    assert(r@.links =~= sc@.links);
    r
}

pub fn less_col_exec(cs: &Vec<usize>, p: usize) -> (r: Vec<usize>)
    ensures
        r@ == less_col(cs@, p as int),
{
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == less_col(cs@, p as int)[j],
        decreases cs@.len() - i,
    {
        let c = cs[i];
        out.push(
            if c > p {
                c - 1
            } else {
                c
            },
        );
        i += 1;
    }
    assert(out@ =~= less_col(cs@, p as int));
    out
}

fn has_col(cs: &Vec<usize>, p: usize) -> (r: bool)
    ensures
        r == cs@.contains(p),
{
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] cs@[j] != p,
        decreases cs@.len() - i,
    {
        if cs[i] == p {
            return true;
        }
        i += 1;
    }
    false
}

fn less_idx_exec(idx: &Vec<Index>, p: usize) -> (r: Vec<Index>)
    ensures
        idxv(r@) == less_idx(idxv(idx@), p as int),
{
    let ghost w = idxv(idx@);
    let mut out: Vec<Index> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(idxv(out@) =~= Seq::empty());
    while i < idx.len()
        invariant
            i <= idx@.len(),
            w == idxv(idx@),
            idxv(out@) == less_idx(w.take(i as int), p as int),
        decreases idx@.len() - i,
    {
        let x = &idx[i];
        let ghost o = out@;
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == x@);
        if !has_col(&x.cols, p) {
            out.push(Index { name: copy_bytes(x.name.as_slice()), cols: less_col_exec(&x.cols, p), uniq: x.uniq });
            assert(idxv(out@) =~= idxv(o).push(out@.last()@));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

fn less_schema(sc: &Schema, p: usize) -> (r: Schema)
    requires
        p < sc@.cols.len(),
    ensures
        r@ == less_cols(STable { schema: sc@, rows: Seq::empty() }, p as int).schema,
{
    let ghost want = sc@.cols.remove(p as int);
    let mut cols: Vec<Col> = Vec::new();
    let mut i = 0;
    while i < sc.cols.len()
        invariant
            i <= sc.cols@.len(),
            p < sc.cols@.len(),
            want == sc@.cols.remove(p as int),
            cols@.len() == if i <= p { i as int } else { i - 1 },
            forall|j: int| 0 <= j < cols@.len() ==> (#[trigger] cols@[j])@ == want[j],
        decreases sc.cols@.len() - i,
    {
        if i != p {
            cols.push(copy_col(&sc.cols[i]));
        }
        i += 1;
    }
    assert(colsv(cols@) =~= want);
    Schema {
        cols,
        pk: less_col_exec(&sc.pk, p),
        idx: less_idx_exec(&sc.idx, p),
        checks: less_checks_exec(&sc.checks, p),
        links: less_links_exec(&sc.links, p),
        kids: copy_names(&sc.kids),
    }
}

fn less_row(r: &Row, p: usize) -> (x: Row)
    requires
        p < r@.len(),
    ensures
        vals(x@) == vals(r@).remove(p as int),
{
    let ghost want = vals(r@).remove(p as int);
    let mut x: Row = Vec::with_capacity(r.len() - 1);
    let mut i = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            p < r@.len(),
            want == vals(r@).remove(p as int),
            x@.len() == if i <= p { i as int } else { i - 1 },
            forall|j: int| 0 <= j < x@.len() ==> (#[trigger] x@[j])@ == want[j],
        decreases r@.len() - i,
    {
        if i != p {
            x.push(r[i].copy());
        }
        i += 1;
    }
    assert(vals(x@) =~= want);
    x
}

/// Each row without its `p`-th value.
fn less_rows(rs: Pile<Row>, p: usize, Ghost(w): Ghost<nat>) -> (r: Pile<Row>)
    requires
        wide(rs@, w),
        p < w,
    ensures
        r@.len() == rs@.len(),
        rows(r@) == rows(rs@).map_values(|r: SRow| r.remove(p as int)),
{
    let ghost all = rs@;
    let ghost want = rows(all).map_values(|r: SRow| r.remove(p as int));
    let mut rs = rs;
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs@.len() == all.len(),
            p < w,
            wide(all, w),
            want == rows(all).map_values(|r: SRow| r.remove(p as int)),
            forall|j: int| 0 <= j < i ==> vals((#[trigger] rs@[j])@) == want[j],
            forall|j: int| i <= j < all.len() ==> #[trigger] rs@[j] == all[j],
        decreases all.len() - i,
    {
        assert(rs@[i as int] == all[i as int]);
        assert(all[i as int]@.len() == w);
        let x = less_row(rs.at(i), p);
        rs.set(i, x);
        i += 1;
    }
    assert(rows(rs@) =~= want);
    rs
}

/// What `reshape_exec` and its parts say.
#[verifier::prophetic]
pub open spec fn reshaped<M: OrderedMap>(a: Meter<M>, b: Meter<M>, table: Name, act: SAlter, db: SDb, r: Result<(), DbErr<M::Error>>) -> bool {
    &&& b.base() == a.base()
    &&& spent(a.work(), b.work(), reshape_cost(db[table], act), 0, !(r matches Err(DbErr::Store(_))))
    &&& match r {
        Ok(_) => alter_sem(table, act, db) matches Ok(d) && ready(b, d),
        Err(DbErr::Sql(e)) => alter_sem(table, act, db) == Err::<SDb, SqlErr>(e) && ready(b, db) && b.view() == a.view(),
        Err(DbErr::Store(_)) => broken(b),
    }
}

#[verifier::spinoff_prover]
fn rename_table<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: &Schema, to: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        reshaped(*old(m), *final(m), table@, SAlter::RenameTable(to@), db, r),
{
    hide(table_wf);
    proof {
        reveal(alter_sem);
        assert(table_wf(db[table@])) by {
            reveal(db_wf);
        }
        assert(db[table@].rows.len() * (1 + sc@.idx.len()) >= 0) by (nonlinear_arith);
    }
    match load_schema(m, to, Ghost(db)) {
        Err(e) => return Err(DbErr::Store(e)),
        Ok(Some(_)) => return Err(DbErr::Sql(SqlErr::TableExists)),
        Ok(None) => {},
    }
    if to.len() > MAX_NAME {
        return Err(DbErr::Sql(SqlErr::TooMany));
    }
    assert(sc@.links.len() == sc.links@.len() && sc@.kids.len() == sc.kids@.len());
    if sc.links.len() > 0 || sc.kids.len() > 0 {
        return Err(DbErr::Sql(SqlErr::ForeignKey));
    }
    let hd = head_exec(true, table);
    let rs = match crate::alter::read_rows(m, &hd, Ghost(sc@), Ghost(table@), Ghost(db)) {
        Ok(rs) => rs,
        Err(e) => return Err(DbErr::Store(e)),
    };
    assert(rows(rs@).len() == rs@.len());
    assert(tbl(sc@, rows(rs@)) == db[table@]);
    match rebuild(m, table, to, sc, sc, rs.all(), Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(DbErr::Store(e)),
    }
    m.give(rs.free());
    Ok(())
}

#[verifier::spinoff_prover]
fn rename_column<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: Schema,
    Ghost(word): Ghost<bool>,
    from: &Vec<u8>,
    to: &Vec<u8>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        reshaped(*old(m), *final(m), table@, SAlter::RenameColumn { word, from: from@, to: to@ }, db, r),
{
    hide(table_wf);
    hide(schema_wf);
    proof {
        reveal(alter_sem);
        assert(table_wf(db[table@])) by {
            reveal(db_wf);
        }
    }
    let p = col_pos_exec(&sc.cols, from);
    if p >= sc.cols.len() {
        return Err(DbErr::Sql(SqlErr::NoSuchColumn));
    }
    if col_pos_exec(&sc.cols, to) < sc.cols.len() {
        return Err(DbErr::Sql(SqlErr::DuplicateColumn));
    }
    let ghost t2 = col_named(db[table@], p as int, to@);
    let Schema { mut cols, pk, idx, checks, links, kids } = sc;
    let ghost c0 = cols@;
    let c = Col { name: copy_bytes(to.as_slice()), ..copy_col(&cols[p]) };
    cols.set(p, c);
    let sc = Schema { cols, pk, idx, checks, links, kids };
    proof {
        assert(sc@.cols =~= colsv(c0).update(p as int, c@));
        assert(sc@ == t2.schema);
        lemma_col_named(db[table@], p as int, to@);
        assert(schema_wf(sc@)) by {
            reveal(table_wf);
        }
        lemma_store_schema(m.view(), db, table@, sc@);
    }
    let key = head_exec(false, table);
    let val = encode_schema(&sc);
    match m.put(key.as_slice(), val.as_slice()) {
        Ok(_) => Ok(()),
        Err(e) => Err(DbErr::Store(e)),
    }
}

#[verifier::spinoff_prover]
fn drop_column<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: &Schema, Ghost(word): Ghost<bool>, col: &Vec<u8>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        reshaped(*old(m), *final(m), table@, SAlter::DropColumn { word, col: col@ }, db, r),
{
    hide(table_wf);
    hide(schema_wf);
    hide(less_idx);
    proof {
        reveal(alter_sem);
        assert(table_wf(db[table@]) && table@.len() <= MAX_NAME) by {
            reveal(db_wf);
        }
        assert(db[table@].rows.len() * (1 + sc@.idx.len()) >= 0) by (nonlinear_arith);
    }
    let p = col_pos_exec(&sc.cols, col);
    if p >= sc.cols.len() {
        return Err(DbErr::Sql(SqlErr::NoSuchColumn));
    }
    if has_col(&sc.pk, p) {
        return Err(DbErr::Sql(SqlErr::PrimaryKey));
    }
    if linked_exec(&sc.links, p) {
        return Err(DbErr::Sql(SqlErr::ForeignKey));
    }
    let ghost t2 = less_cols(db[table@], p as int);
    let hd = head_exec(true, table);
    let rs = match crate::alter::read_rows(m, &hd, Ghost(sc@), Ghost(table@), Ghost(db)) {
        Ok(rs) => rs,
        Err(e) => return Err(DbErr::Store(e)),
    };
    assert(rows(rs@).len() == rs@.len());
    let rs = less_rows(rs, p, Ghost(sc@.cols.len()));
    let sc2 = less_schema(sc, p);
    proof {
        lemma_less_cols(db[table@], p as int);
        assert(tbl(sc2@, rows(rs@)) == t2);
    }
    match rebuild(m, table, table, sc, &sc2, rs.all(), Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(DbErr::Store(e)),
    }
    assert(db.remove(table@).insert(table@, t2) =~= db.insert(table@, t2));
    m.give(rs.free());
    Ok(())
}

/// `sem::alter_sem` of a table that there is.
pub fn reshape_exec<M: OrderedMap>(m: &mut Meter<M>, table: &Vec<u8>, sc: Schema, act: &Alter, Ghost(db): Ghost<SDb>) -> (r: Result<(), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        reshaped(*old(m), *final(m), table@, act@, db, r),
{
    match act {
        Alter::RenameTable(to) => rename_table(m, table, &sc, to, Ghost(db)),
        Alter::RenameColumn { word, from, to } => rename_column(m, table, sc, Ghost(*word), from, to, Ghost(db)),
        Alter::DropColumn { word, col } => drop_column(m, table, &sc, Ghost(*word), col, Ghost(db)),
    }
}

} // verus!
