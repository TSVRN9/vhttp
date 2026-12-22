//! The source rows of a statement, proved equal to `steps` over `sem::cross`: nested loops, each over a range of its table's
//! primary key, ended early once LIMIT is reached.
use crate::ast::Name;
use crate::codec::*;
use crate::cursor::*;
use crate::ixscan::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::plan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
use crate::store::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// A table to scan.
pub struct Tab {
    pub name: Ghost<Name>,
    /// `head(true, name)`
    pub head: Vec<u8>,
    pub schema: Schema,
}

pub open spec fn tab_ok(t: Tab, db: SDb) -> bool {
    &&& db.dom().contains(t.name@)
    &&& db[t.name@].schema == t.schema@
    &&& t.head@ == head(true, t.name@)
}

pub open spec fn tabs_ok(tabs: Seq<Tab>, db: SDb) -> bool {
    forall|i: int| 0 <= i < tabs.len() ==> tab_ok(#[trigger] tabs[i], db)
}

pub open spec fn tab_rows(tabs: Seq<Tab>, db: SDb) -> Seq<Seq<SRow>> {
    tabs.map_values(|t: Tab| db[t.name@].rows)
}

/// Where a scan with lower bounds `lo` starts.
pub proof fn lemma_scan_start(db: SDb, n: Name, lo: SRow, i: int) -> (r: int)
    requires
        db_wf(db),
        db.dom().contains(n),
        0 <= i <= db[n].rows.len(),
        forall|j: int| i <= j < db[n].rows.len() ==> row_cmp(lo, key_of(db[n].schema, #[trigger] db[n].rows[j])) != Ordering::Greater,
    ensures
        scan_at(db, n, row_key(n, lo), r),
        forall|j: int| 0 <= j < r ==> row_cmp(lo, key_of(db[n].schema, #[trigger] db[n].rows[j])) == Ordering::Greater,
    decreases i,
{
    let sc = db[n].schema;
    let rs = db[n].rows;
    assert(table_wf(db[n]));
    if i == 0 || row_cmp(lo, key_of(sc, rs[i - 1])) == Ordering::Greater {
        assert forall|j: int| 0 <= j < i implies row_cmp(lo, key_of(sc, #[trigger] rs[j])) == Ordering::Greater by {
            if j < i - 1 && row_cmp(lo, key_of(sc, rs[j])) != Ordering::Greater {
                lemma_row_trans(lo, key_of(sc, rs[j]), key_of(sc, rs[i - 1]));
            }
        }
        assert forall|j: int| #[trigger] row_at(db, n, j) implies (bytes_cmp(row_key(n, lo), key_at(db, n, j)) != Ordering::Greater
            <==> j >= i) by {
            lemma_row_key_cmp(n, lo, key_of(sc, rs[j]));
        }
        assert(row_key(n, lo) == head(true, n) + enc_vals(lo));
        i
    } else {
        lemma_scan_start(db, n, lo, i - 1)
    }
}

proof fn lemma_key_leads(sc: SSchema, r: SRow)
    requires
        schema_wf(sc),
    ensures
        leads(key_of(sc, r), sc.pk, r),
        cols_in(sc, sc.pk),
{
}

proof fn lemma_rest_past(q: SStage, acc: Acc, w: SRow, t: STable, hi: SRow, i: int, ts: Seq<Seq<SRow>>)
    requires
        table_wf(t),
        0 <= i < t.rows.len(),
        key_bounds(q.pred, w, t.schema, t.schema.pk, true, hi),
        past(hi, key_of(t.schema, t.rows[i])),
    ensures
        steps(q, acc, cross_rows(w, t.rows.skip(i), ts)) == acc,
{
    let (sc, rs) = (t.schema, t.rows);
    assert forall|j: int| 0 <= j < rs.skip(i).len() implies kills(q.pred, w + #[trigger] rs.skip(i)[j]) by {
        let l = rs[i + j];
        assert(rs.skip(i)[j] == l);
        if j > 0 {
            lemma_past_mono(hi, key_of(sc, rs[i]), key_of(sc, l));
        }
        lemma_key_leads(sc, l);
        lemma_out_of_bounds(q.pred, w, sc, sc.pk, true, hi, l, key_of(sc, l));
    }
    lemma_rows_killed(q, acc, w, rs.skip(i), ts);
}

proof fn lemma_scan_step(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, i: int, ts: Seq<Seq<SRow>>)
    requires
        0 <= i < rs.len(),
        ts.len() > 0,
    ensures
        steps(q, acc, cross_rows(w, rs.skip(i), ts)) == steps(
            q,
            steps(q, acc, cross(w + rs[i], ts.skip(1))),
            cross_rows(w, rs.skip(i + 1), ts),
        ),
{
    let left = rs.skip(i);
    assert(left[0] == rs[i]);
    assert(left.skip(1) =~= rs.skip(i + 1));
    lemma_steps_add(q, acc, cross(w + rs[i], ts.skip(1)), cross_rows(w, rs.skip(i + 1), ts));
}

pub proof fn lemma_ready_wf<M: OrderedMap>(m: M, db: SDb, n: Name)
    requires
        ready(m, db),
        db.dom().contains(n),
    ensures
        db_wf(db),
        table_wf(db[n]),
        schema_wf(db[n].schema),
{
}

proof fn lemma_last_table(q: SStage, acc: Acc, w: SRow, ts: Seq<Seq<SRow>>)
    ensures
        ts.len() == 0 ==> steps(q, acc, cross(w, ts)) == step(q, acc, w),
        ts.len() > 0 ==> cross(w, ts) == cross_rows(w, ts[0], ts),
{
    let one = seq![w];
    assert(one.skip(1) =~= Seq::<SRow>::empty());
    reveal_with_fuel(steps, 2);
}

proof fn lemma_no_rows(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, ts: Seq<Seq<SRow>>)
    requires
        rs.len() == 0,
    ensures
        steps(q, acc, cross_rows(w, rs, ts)) == acc,
{
}

/// The rows from `lo` on give all there is.
proof fn lemma_scan_from(q: SStage, acc: Acc, w: SRow, db: SDb, n: Name, lo: SRow, ts: Seq<Seq<SRow>>) -> (i: int)
    requires
        db_wf(db),
        db.dom().contains(n),
        key_bounds(q.pred, w, db[n].schema, db[n].schema.pk, false, lo),
        ts.len() > 0,
    ensures
        scan_at(db, n, row_key(n, lo), i),
        steps(q, acc, cross_rows(w, db[n].rows, ts)) == steps(q, acc, cross_rows(w, db[n].rows.skip(i), ts)),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    let i = lemma_scan_start(db, n, lo, rs.len() as int);
    assert forall|j: int| 0 <= j < i implies kills(q.pred, w + #[trigger] rs[j]) by {
        lemma_key_leads(sc, rs[j]);
        lemma_out_of_bounds(q.pred, w, sc, sc.pk, false, lo, rs[j], key_of(sc, rs[j]));
    }
    lemma_skip_killed(q, acc, w, rs, i, ts);
    i
}

/// Runs the rows of `tabs[d..]`, each after `row`, through the stage.
pub fn scan<M: OrderedMap>(m: &mut M, q: &Stage, s: &mut Sink, tabs: &Vec<Tab>, d: usize, row: &mut Row, Ghost(db): Ghost<SDb>) -> (r: Result<
    (),
    M::Error,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d <= tabs@.len(),
        wide(old(s).rows@, q.out@.len()),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross(vals(old(row)@), tab_rows(tabs@, db).skip(d as int)))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 2nat,
{
    proof {
        lemma_last_table(q@, s.acc(), vals(row@), tab_rows(tabs@, db).skip(d as int));
    }
    if d == tabs.len() {
        step_exec(q, s, row);
        Ok(())
    } else {
        let _count = tabs.len();
        scan_table(m, q, s, tabs, d, row, Ghost(db), Ghost(tab_rows(tabs@, db).skip(d as int)))
    }
}

/// One row `x` of the table before `d`, and all that comes with it.
fn scan_row<M: OrderedMap>(m: &mut M, q: &Stage, s: &mut Sink, tabs: &Vec<Tab>, d: usize, row: &mut Row, x: Row, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d <= tabs@.len(),
        wide(old(s).rows@, q.out@.len()),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(
                    q@,
                    old(s).acc(),
                    cross(vals(old(row)@) + vals(x@), tab_rows(tabs@, db).skip(d as int)),
                )
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 3nat,
{
    let len = row.len();
    let ghost row0 = row@;
    let mut x = x;
    let ghost x0 = x@;
    row.append(&mut x);
    assert(vals(row@) =~= vals(row0) + vals(x0));
    scan(m, q, s, tabs, d, row, Ghost(db))?;
    row.truncate(len);
    assert(row@ =~= row0);
    Ok(())
}

fn scan_table<M: OrderedMap>(
    m: &mut M,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<Seq<SRow>>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_rows(tabs@, db).skip(d as int),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), ts[0], ts))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 1nat,
{
    hide(stores);
    hide(schema_wf);
    hide(path_ok);
    let t = &tabs[d];
    proof {
        assert(tab_ok(tabs@[d as int], db));
        lemma_ready_wf(*m, db, t.name@);
    }
    let p = choose_path(&q.pred, row, &t.schema);
    proof {
        reveal(path_ok);
    }
    match p.ix {
        None => scan_pk(m, q, s, tabs, d, row, &p.lo, &p.hi, Ghost(db), Ghost(ts)),
        Some(j) => scan_ix(m, q, s, tabs, d, row, j, &p.lo, &p.hi, Ghost(db), Ghost(ts)),
    }
}

/// Whether a row's primary key is past the upper bounds.
fn past_key(hi: &Vec<Value>, sc: &Schema, x: &Row) -> (r: bool)
    requires
        schema_wf(sc@),
        x@.len() == sc@.cols.len(),
        hi@.len() <= sc@.pk.len(),
    ensures
        r == past(vals(hi@), key_of(sc@, vals(x@))),
{
    assert forall|i: int| 0 <= i < sc.pk@.len() implies #[trigger] sc.pk@[i] < x@.len() by {
        assert(sc@.pk[i] < sc@.cols.len());
    }
    past_exec(hi, &sc.pk, x, Ghost(key_of(sc@, vals(x@))))
}

/// `scan_table` over the range `lo` to `hi` of the primary key.
fn scan_pk<M: OrderedMap>(
    m: &mut M,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    lo: &Vec<Value>,
    hi: &Vec<Value>,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<Seq<SRow>>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_rows(tabs@, db).skip(d as int),
        key_bounds(q@.pred, vals(old(row)@), tabs@[d as int].schema@, tabs@[d as int].schema@.pk, false, vals(lo@)),
        key_bounds(q@.pred, vals(old(row)@), tabs@[d as int].schema@, tabs@[d as int].schema@.pk, true, vals(hi@)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), ts[0], ts))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(table_wf);
    hide(schema_wf);
    hide(row_ok);
    hide(sorted_rows);
    hide(key_bounds);
    hide(steps);
    hide(cross_rows);
    hide(cross);
    hide(scan_at);
    hide(past);
    let ghost w = vals(row@);
    let ghost acc0 = s.acc();
    let t = &tabs[d];
    let ghost n = t.name@;
    let ghost rs = db[n].rows;
    let ghost sc = db[n].schema;
    let ghost rest = ts.skip(1);
    assert(tab_ok(tabs@[d as int], db));
    assert(ts[0] == rs);
    assert(rest =~= tab_rows(tabs@, db).skip(d + 1));
    proof {
        lemma_ready_wf(*m, db, n);
    }
    let mut from = copy_bytes(t.head.as_slice());
    push_vals(&mut from, lo);
    let mut to = copy_bytes(t.head.as_slice());
    push_vals(&mut to, hi);
    let mut cur = Cursor::new(from, cap_exec(to.as_slice()));
    let ghost want = steps(q@, acc0, cross_rows(w, rs, ts));
    let ghost mut i = lemma_scan_from(q@, acc0, w, db, n, vals(lo@), ts);
    let ghost view0 = m.view();
    let ghost row0 = row@;
    assert(hi@.len() <= sc.pk.len()) by {
        reveal(key_bounds);
    }
    loop
        invariant_except_break
            scan_at(db, n, cur.at(), i),
        invariant
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            tabs_ok(tabs@, db),
            d < tabs@.len() <= usize::MAX,
            n == t.name@,
            rs == db[n].rows,
            sc == db[n].schema,
            tab_ok(*t, db),
            db_wf(db),
            table_wf(db[n]),
            schema_wf(sc),
            ts.len() > 0,
            rest == ts.skip(1),
            rest == tab_rows(tabs@, db).skip(d + 1),
            row@ == row0,
            w == vals(row0),
            hi@.len() <= sc.pk.len(),
            key_bounds(q@.pred, w, sc, sc.pk, true, vals(hi@)),
            wide(s.rows@, q.out@.len()),
            cur.good(view0),
            cur.to() == cap(head(true, n) + enc_vals(vals(hi@))),
            steps(q@, s.acc(), cross_rows(w, rs.skip(i), ts)) == want,
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            row@ == row0,
            wide(s.rows@, q.out@.len()),
            s.acc() == want,
        decreases rs.len() - i,
    {
        if full_exec(q, s) {
            proof {
                lemma_steps_full(q@, s.acc(), cross_rows(w, rs.skip(i), ts));
            }
            break;
        }
        match next_row(m, &t.head, &mut cur, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    if i < rs.len() {
                        lemma_cap_past(head(true, n), vals(hi@), key_of(sc, rs[i]));
                        lemma_rest_past(q@, s.acc(), w, db[n], vals(hi@), i, ts);
                    } else {
                        lemma_no_rows(q@, s.acc(), w, rs.skip(i), ts);
                    }
                }
                break;
            },
            Ok(Some((_, x))) => {
                if past_key(hi, &t.schema, &x) {
                    proof {
                        lemma_rest_past(q@, s.acc(), w, db[n], vals(hi@), i, ts);
                    }
                    break;
                }
                proof {
                    lemma_scan_step(q@, s.acc(), w, rs, i, ts);
                }
                scan_row(m, q, s, tabs, d + 1, row, x, Ghost(db))?;
                proof {
                    i = i + 1;
                }
            },
        }
    }
    Ok(())
}

/// Rows up to the `j`-th add nothing.
proof fn lemma_scan_jump(q: SStage, acc: Acc, w: SRow, rs: Seq<SRow>, i: int, j: int, ts: Seq<Seq<SRow>>)
    requires
        0 <= i <= j <= rs.len(),
        ts.len() > 0,
        forall|a: int| i <= a < j ==> kills(q.pred, w + #[trigger] rs[a]),
    ensures
        steps(q, acc, cross_rows(w, rs.skip(i), ts)) == steps(q, acc, cross_rows(w, rs.skip(j), ts)),
{
    let left = rs.skip(i);
    assert forall|a: int| 0 <= a < j - i implies kills(q.pred, w + #[trigger] left[a]) by {
        assert(left[a] == rs[i + a]);
    }
    lemma_skip_killed(q, acc, w, left, j - i, ts);
    assert(left.skip(j - i) =~= rs.skip(j));
}

/// `scan_table` over a range of the `j`-th index.
fn scan_ix<M: OrderedMap>(
    m: &mut M,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    j: usize,
    lo: &Vec<Value>,
    hi: &Vec<Value>,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<Seq<SRow>>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_rows(tabs@, db).skip(d as int),
        j < tabs@[d as int].schema@.idx.len(),
        key_bounds(q@.pred, vals(old(row)@), tabs@[d as int].schema@, tabs@[d as int].schema@.idx[j as int].cols, false, vals(lo@)),
        key_bounds(q@.pred, vals(old(row)@), tabs@[d as int].schema@, tabs@[d as int].schema@.idx[j as int].cols, true, vals(hi@)),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), ts[0], ts))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(schema_wf);
    hide(row_ok);
    hide(sorted_rows);
    hide(cols_in);
    hide(bounds);
    hide(idx_wf);
    hide(key_bounds);
    hide(steps);
    hide(cross_rows);
    hide(cross);
    hide(picks);
    hide(rising);
    hide(todo);
    let ghost w = vals(row@);
    let ghost acc0 = s.acc();
    let t = &tabs[d];
    let ghost n = t.name@;
    let ghost rs = db[n].rows;
    let ghost sc = db[n].schema;
    let ghost view0 = m.view();
    let ghost row0 = row@;
    let ghost want = steps(q@, acc0, cross_rows(w, rs, ts));
    assert(tab_ok(tabs@[d as int], db));
    assert(ts[0] == rs);
    assert(ts.skip(1) =~= tab_rows(tabs@, db).skip(d + 1));
    proof {
        lemma_ready_wf(*m, db, n);
    }
    let ks = read_index(m, &t.head, &t.schema, j, lo, hi, Ghost(q@.pred), Ghost(w), Ghost(n), Ghost(db))?;
    let ks = sort_keys(ks, t.schema.pk.len(), Ghost(q@.pred), Ghost(w), Ghost(sc), Ghost(rs));
    let ghost kv = rows(ks@);
    let ghost mut i: int = 0;
    let mut l = 0;
    proof {
        lemma_todo_start(q@.pred, w, sc, rs, kv);
        assert(rs.skip(0) =~= rs);
    }
    while l < ks.len()
        invariant
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            tabs_ok(tabs@, db),
            d < tabs@.len() <= usize::MAX,
            n == t.name@,
            rs == db[n].rows,
            sc == db[n].schema,
            tab_ok(*t, db),
            sorted_rows(sc, rs),
            ts.len() > 0,
            ts.skip(1) == tab_rows(tabs@, db).skip(d + 1),
            row@ == row0,
            w == vals(row0),
            wide(s.rows@, q.out@.len()),
            kv == rows(ks@),
            rising(kv),
            l <= ks@.len(),
            0 <= i <= rs.len(),
            full(q@, s.acc()) || todo(q@.pred, w, sc, rs, kv, l as int, i),
            steps(q@, s.acc(), cross_rows(w, rs.skip(i), ts)) == want,
        ensures
            full(q@, s.acc()) || l == ks@.len(),
        decreases ks@.len() - l,
    {
        if full_exec(q, s) {
            break;
        }
        let ghost a = lemma_todo_step(q@.pred, w, sc, rs, kv, l as int, i);
        proof {
            lemma_scan_jump(q@, s.acc(), w, rs, i, a, ts);
            lemma_scan_step(q@, s.acc(), w, rs, a, ts);
            assert(kv[l as int] == vals(ks@[l as int]@));
        }
        let x = fetch_row(m, &t.head, &ks[l], Ghost(n), Ghost(a), Ghost(db))?;
        scan_row(m, q, s, tabs, d + 1, row, x, Ghost(db))?;
        l += 1;
        proof {
            i = a + 1;
        }
    }
    proof {
        if full(q@, s.acc()) {
            lemma_steps_full(q@, s.acc(), cross_rows(w, rs.skip(i), ts));
        } else {
            lemma_todo_end(q@.pred, w, sc, rs, kv, i);
            lemma_scan_jump(q@, s.acc(), w, rs, i, rs.len() as int, ts);
            lemma_no_rows(q@, s.acc(), w, rs.skip(rs.len() as int), ts);
        }
    }
    Ok(())
}

pub proof fn lemma_cross_one(rs: Seq<SRow>)
    ensures
        cross(Seq::empty(), seq![rs]) == rs,
{
    lemma_cross_rows_one(rs, seq![rs]);
}

proof fn lemma_cross_rows_one(rs: Seq<SRow>, ts: Seq<Seq<SRow>>)
    requires
        ts.len() == 1,
    ensures
        cross_rows(Seq::empty(), rs, ts) == rs,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_cross_rows_one(rs.skip(1), ts);
        assert(Seq::<SVal>::empty() + rs[0] =~= rs[0]);
        assert(ts.skip(1).len() == 0);
        assert(cross(rs[0], ts.skip(1)) == seq![rs[0]]);
        assert(seq![rs[0]] + rs.skip(1) =~= rs);
    }
}

/// The result of a stage over all of `tabs`.
pub fn collect_scan<M: OrderedMap>(m: &mut M, q: &Stage, tabs: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Result<Vec<Row>, SqlErr>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                Ok(v) => collect(q@, cross(Seq::empty(), tab_rows(tabs@, db))) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(
                    v@,
                    q.out@.len(),
                ),
                Err(e) => collect(q@, cross(Seq::empty(), tab_rows(tabs@, db))) == Err::<Seq<SRow>, SqlErr>(e),
            },
            Err(_) => broken(*final(m)),
        },
{
    let mut s = Sink::new();
    let mut row: Row = Vec::new();
    assert(vals(row@) =~= Seq::empty());
    assert(tab_rows(tabs@, db).skip(0) =~= tab_rows(tabs@, db));
    scan(m, q, &mut s, tabs, 0, &mut row, Ghost(db))?;
    Ok(s.done())
}

} // verus!
