//! The source rows of a statement, proved equal to `steps` over `sem::cross`: nested loops, each over a range of its table's
//! primary key, ended early once LIMIT is reached.
use crate::ast::Name;
use crate::codec::*;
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

proof fn lemma_rest_past(q: SStage, acc: Acc, w: SRow, t: STable, hi: SRow, i: int, ts: Seq<Seq<SRow>>)
    requires
        table_wf(t),
        0 <= i < t.rows.len(),
        key_bounds(q.pred, w, t.schema, true, hi),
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
        lemma_out_of_bounds(q.pred, w, sc, true, hi, l);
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
        key_bounds(q.pred, w, db[n].schema, false, lo),
        ts.len() > 0,
    ensures
        scan_at(db, n, row_key(n, lo), i),
        steps(q, acc, cross_rows(w, db[n].rows, ts)) == steps(q, acc, cross_rows(w, db[n].rows.skip(i), ts)),
{
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    let i = lemma_scan_start(db, n, lo, rs.len() as int);
    assert forall|j: int| 0 <= j < i implies kills(q.pred, w + #[trigger] rs[j]) by {
        lemma_out_of_bounds(q.pred, w, sc, false, lo, rs[j]);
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
    let lo = find_bounds(&q.pred, row, &t.schema, false);
    let hi = find_bounds(&q.pred, row, &t.schema, true);
    let mut from = copy_bytes(t.head.as_slice());
    push_vals(&mut from, &lo);
    let ghost want = steps(q@, acc0, cross_rows(w, rs, ts));
    let ghost mut i = lemma_scan_from(q@, acc0, w, db, n, vals(lo@), ts);
    let ghost view0 = m.view();
    let ghost row0 = row@;
    loop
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
            key_bounds(q@.pred, w, sc, true, vals(hi@)),
            wide(s.rows@, q.out@.len()),
            scan_at(db, n, from@, i),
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
        match next_row(m, &t.head, &from, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    lemma_no_rows(q@, s.acc(), w, rs.skip(i), ts);
                }
                break;
            },
            Ok(Some((k, x))) => {
                if past_exec(&hi, &t.schema, &x) {
                    proof {
                        lemma_rest_past(q@, s.acc(), w, db[n], vals(hi@), i, ts);
                    }
                    break;
                }
                proof {
                    lemma_scan_step(q@, s.acc(), w, rs, i, ts);
                    lemma_scan_next(db, n, i);
                }
                scan_row(m, q, s, tabs, d + 1, row, x, Ghost(db))?;
                from = k;
                let ghost k0 = from@;
                from.push(0);
                proof {
                    assert(from@ =~= k0 + seq![0u8]);
                    i = i + 1;
                }
            },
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
