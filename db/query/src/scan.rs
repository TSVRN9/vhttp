//! The source rows of a statement, proved equal to `steps` over `sem::cross`: nested loops, each over a range of its table's
//! primary key, ended early once LIMIT is reached.
use crate::ast::Name;
use crate::codec::*;
use crate::cursor::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::gather::*;
use crate::ixscan::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::plan::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::uniq::rows_in;
use crate::val::*;
use crate::ways::*;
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

pub open spec fn tab_tables(tabs: Seq<Tab>, db: SDb) -> Seq<STable> {
    tabs.map_values(|t: Tab| db[t.name@])
}

/// A scan from the head on gives the whole table.
pub proof fn lemma_scan_all(db: SDb, n: Name)
    requires
        db_wf(db),
        db.dom().contains(n),
    ensures
        scan_at(db, n, head(true, n), 0),
{
    let rs = db[n].rows;
    let i = lemma_scan_start(db, n, Seq::empty(), rs.len() as int);
    assert(enc_vals(Seq::<SVal>::empty()) =~= Seq::<u8>::empty());
    assert(row_key(n, Seq::empty()) =~= head(true, n));
    if i > 0 {
        assert(row_cmp(Seq::empty(), key_of(db[n].schema, rs[0])) != Ordering::Greater);
    }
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
    reveal(db_wf);
    reveal(stores);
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
    reveal(db_wf);
    reveal(stores);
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

/// The rows from the `i`-th on, by the primary key: none is below the bounds, so those inside are all up to the first past them.
pub open spec fn from_there(p: SPath, sc: SSchema, rs: Seq<SRow>, i: int) -> bool {
    &&& 0 <= i <= rs.len()
    &&& p.ix is None
    &&& forall|j: int| i <= j < rs.len() ==> row_cmp(p.lo, key_of(sc, #[trigger] rs[j])) != Ordering::Greater
    &&& sorted_rows(sc, rs)
}

/// The rows from `lo` on give all there is.
pub proof fn lemma_scan_from(db: SDb, n: Name, p: SPath) -> (i: int)
    requires
        db_wf(db),
        db.dom().contains(n),
        p.ix is None,
    ensures
        scan_at(db, n, row_key(n, p.lo), i),
        from_there(p, db[n].schema, db[n].rows, i),
        wanted(p, db[n].schema, db[n].rows) == wanted(p, db[n].schema, db[n].rows.skip(i)),
{
    reveal(db_wf);
    reveal(stores);
    let (sc, rs) = (db[n].schema, db[n].rows);
    assert(table_wf(db[n]));
    let i = lemma_scan_start(db, n, p.lo, rs.len() as int);
    assert forall|j: int| i <= j < rs.len() implies row_cmp(p.lo, key_of(sc, #[trigger] rs[j])) != Ordering::Greater by {
        assert(row_at(db, n, j));
        lemma_row_key_cmp(n, p.lo, key_of(sc, rs[j]));
    }
    lemma_wanted_skip(p, sc, rs, i);
    i
}

/// The `i`-th row is past the bounds: nothing is left. Or it is not: it is the next one.
pub proof fn lemma_there(p: SPath, sc: SSchema, rs: Seq<SRow>, i: int)
    requires
        from_there(p, sc, rs, i),
    ensures
        i == rs.len() ==> wanted(p, sc, rs.skip(i)).len() == 0,
        i < rs.len() && past(p.hi, key_of(sc, rs[i])) ==> wanted(p, sc, rs.skip(i)).len() == 0,
        i < rs.len() && !past(p.hi, key_of(sc, rs[i])) ==> {
            &&& wanted(p, sc, rs.skip(i)) == seq![rs[i]] + wanted(p, sc, rs.skip(i + 1))
            &&& from_there(p, sc, rs, i + 1)
        },
{
    if i < rs.len() {
        assert(rs.skip(i)[0] == rs[i]);
        assert(rs.skip(i).skip(1) =~= rs.skip(i + 1));
        if past(p.hi, key_of(sc, rs[i])) {
            let t = rs.skip(i);
            assert forall|j: int| 0 <= j < t.len() implies !inside(p, sc, #[trigger] t[j]) by {
                assert(t[j] == rs[i + j]);
                if j > 0 {
                    lemma_past_mono(p.hi, key_of(sc, rs[i]), key_of(sc, rs[i + j]));
                }
            }
            lemma_wanted_skip(p, sc, t, t.len() as int);
            assert(t.skip(t.len() as int).len() == 0);
        }
    }
}

/// What a scan spends: no more than `c`, and what it adds to the sink (from `n0` to `n1` rows), which is at most one row for each
/// entry read, and `one` for a scan of no table.
pub open spec fn scanned(b0: Work, b1: Work, c: Cost, n0: nat, n1: nat, one: nat, ok: bool) -> bool {
    &&& spent(b0, b1, c, (n1 - n0) as nat, ok)
    &&& ok ==> n0 <= n1 <= n0 + (b1.reads - b0.reads) + one
}

proof fn lemma_tables(tabs: Seq<Tab>, db: SDb, d: int)
    requires
        0 <= d <= tabs.len(),
    ensures
        rows_of(tab_tables(tabs, db).skip(d)) == tab_rows(tabs, db).skip(d),
        d < tabs.len() ==> {
            &&& tab_tables(tabs, db).skip(d)[0] == db[tabs[d].name@]
            &&& tab_tables(tabs, db).skip(d).skip(1) == tab_tables(tabs, db).skip(d + 1)
            &&& tab_rows(tabs, db).skip(d)[0] == db[tabs[d].name@].rows
            &&& tab_rows(tabs, db).skip(d).skip(1) == tab_rows(tabs, db).skip(d + 1)
        },
{
    assert(rows_of(tab_tables(tabs, db).skip(d)) =~= tab_rows(tabs, db).skip(d));
    if d < tabs.len() {
        assert(tab_tables(tabs, db).skip(d).skip(1) =~= tab_tables(tabs, db).skip(d + 1));
        assert(tab_rows(tabs, db).skip(d).skip(1) =~= tab_rows(tabs, db).skip(d + 1));
    }
}

/// Runs the rows of `tabs[d..]`, each after `row`, through the stage.
#[verifier::spinoff_prover]
pub fn scan<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, s: &mut Sink, tabs: &Vec<Tab>, d: usize, row: &mut Row, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d <= tabs@.len(),
        wide(old(s).rows@, q.out@.len()),
    ensures
        final(m).base() == old(m).base(),
        scanned(
            old(m).work(),
            final(m).work(),
            scan_cost(q@, old(s).acc(), vals(old(row)@), tab_tables(tabs@, db).skip(d as int)),
            old(s).rows@.len(),
            final(s).rows@.len(),
            if d == tabs@.len() { 1 } else { 0 },
            r is Ok,
        ),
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
    hide(scan_cost);
    hide(cross);
    hide(steps);
    proof {
        lemma_tables(tabs@, db, d as int);
        lemma_no_tables(q@, s.acc(), vals(row@), tab_tables(tabs@, db).skip(d as int));
        lemma_last_table(q@, s.acc(), vals(row@), tab_rows(tabs@, db).skip(d as int));
    }
    if d == tabs.len() {
        assert(tab_rows(tabs@, db).skip(d as int).len() == 0);
        assert(tab_tables(tabs@, db).skip(d as int).len() == 0);
        step_exec(m, q, s, row);
        Ok(())
    } else {
        let _count = tabs.len();
        scan_table(m, q, s, tabs, d, row, Ghost(db), Ghost(tab_tables(tabs@, db).skip(d as int)))
    }
}

/// One row `x` of the table before `d`, and all that comes with it.
#[verifier::spinoff_prover]
fn scan_row<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, s: &mut Sink, tabs: &Vec<Tab>, d: usize, row: &mut Row, x: Row, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d <= tabs@.len(),
        wide(old(s).rows@, q.out@.len()),
    ensures
        final(m).base() == old(m).base(),
        scanned(
            old(m).work(),
            final(m).work(),
            scan_cost(q@, old(s).acc(), vals(old(row)@) + vals(x@), tab_tables(tabs@, db).skip(d as int)),
            old(s).rows@.len(),
            final(s).rows@.len(),
            if d == tabs@.len() { 1 } else { 0 },
            r is Ok,
        ),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross(vals(old(row)@) + vals(x@), tab_rows(tabs@, db).skip(d as int)))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 3nat,
{
    hide(scan_cost);
    hide(cross);
    hide(steps);
    let len = row.len();
    let ghost row0 = row@;
    let mut x = x;
    let ghost x0 = x@;
    row.append(&mut x);
    assert(vals(row@) =~= vals(row0) + vals(x0));
    match scan(m, q, s, tabs, d, row, Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(e),
    }
    row.truncate(len);
    assert(row@ =~= row0);
    Ok(())
}

#[verifier::spinoff_prover]
fn scan_table<M: OrderedMap>(
    m: &mut Meter<M>,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<STable>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_tables(tabs@, db).skip(d as int),
    ensures
        final(m).base() == old(m).base(),
        scanned(
            old(m).work(),
            final(m).work(),
            scan_cost(q@, old(s).acc(), vals(old(row)@), ts),
            old(s).rows@.len(),
            final(s).rows@.len(),
            0,
            r is Ok,
        ),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), ts[0].rows, rows_of(ts)))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 1nat,
{
    hide(schema_wf);
    hide(inside);
    hide(rows_cost);
    hide(steps);
    hide(cross_rows);
    hide(wanted);
    hide(scan_cost);
    let t = &tabs[d];
    let ghost w = vals(row@);
    proof {
        assert(tab_ok(tabs@[d as int], db));
        lemma_ready_wf(*m, db, t.name@);
        lemma_tables(tabs@, db, d as int);
    }
    let ghost sc = ts[0].schema;
    let ghost rs = ts[0].rows;
    let ghost ps = plan(q@.pred, w, sc);
    proof {
        assert(table_wf(ts[0]));
        lemma_table_cost(q@, s.acc(), w, ts);
    }
    let p = choose_plan(&q.pred, row, &t.schema);
    proof {
        lemma_any_steps(q@, s.acc(), w, ts[0], rs, rows_of(ts));
    }
    match p {
        Plan::One(p) => {
            proof {
                lemma_any_one(p@, sc, rs);
            }
            match p.ix {
                None => scan_pk(m, q, s, tabs, d, row, &p, Ghost(db), Ghost(ts)),
                Some(j) => {
                    let ghost b0 = m.work();
                    let ghost want = wanted(p@, sc, rs);
                    proof {
                        lemma_reached(p@, sc, rs);
                    }
                    let ks = match read_index(m, &t.head, &t.schema, &p, j, Ghost(t.name@), Ghost(db)) {
                        Ok(x) => x,
                        Err(e) => return Err(e),
                    };
                    let ghost b1 = m.work();
                    proof {
                        lemma_wanted_rows(ps, sc, rs);
                        lemma_scan_free(q@, s.acc(), w, want, ts);
                        lemma_keys_done(b0, b1, keys_cost(ps, sc, rs), rows_cost(q@, s.acc(), w, want, ts), want.len(), s.rows@.len());
                    }
                    scan_keys(m, q, s, tabs, d, row, ks, Ghost(want), Ghost(db), Ghost(ts))
                },
            }
        },
        Plan::Many(c) => {
            let ghost b0 = m.work();
            let ghost want = wanted_any(ps, sc, rs);
            let ks = match read_ways(m, &t.head, &t.schema, c, &q.pred, row, Ghost(t.name@), Ghost(db)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let ghost b1 = m.work();
            proof {
                lemma_wanted_rows(ps, sc, rs);
                lemma_scan_free(q@, s.acc(), w, want, ts);
                lemma_keys_done(b0, b1, keys_cost(ps, sc, rs), rows_cost(q@, s.acc(), w, want, ts), want.len(), s.rows@.len());
            }
            scan_keys(m, q, s, tabs, d, row, ks, Ghost(want), Ghost(db), Ghost(ts))
        },
    }
}

proof fn lemma_in_at(a: Seq<SRow>, rs: Seq<SRow>, l: int) -> (i: int)
    requires
        rows_in(a, rs),
        0 <= l < a.len(),
    ensures
        0 <= i < rs.len(),
        rs[i] == a[l],
{
    assert(rs.contains(a[l]));
    choose|i: int| 0 <= i < rs.len() && rs[i] == a[l]
}

/// The rows wanted are rows of the table.
proof fn lemma_wanted_rows(ps: Seq<SPath>, sc: SSchema, rs: Seq<SRow>)
    ensures
        rows_in(wanted_any(ps, sc, rs), rs),
{
    assert forall|l: int| 0 <= l < wanted_any(ps, sc, rs).len() implies rs.contains(#[trigger] wanted_any(ps, sc, rs)[l]) by {
        let i = lemma_any_from(ps, sc, rs, l);
        assert(rs[i] == wanted_any(ps, sc, rs)[l]);
    }
}

/// The bill of a scan by keys: `k` keys were found for `c`, and stay in memory while their rows, which cost `all`, are read.
proof fn lemma_keys_done(b0: Work, b1: Work, c: Cost, all: Cost, k: nat, n0: nat)
    requires
        k <= c.peak,
        c.writes == 0,
        all.writes == 0,
        spent(b0, b1, Cost { peak: (c.peak - k) as nat, ..c }, k, true),
    ensures
        b1.held >= k,
        forall|b: Work, n: nat, ok: bool| #[trigger]
            scanned(Work { held: (b1.held - k) as nat, ..b1 }, b, Cost { peak: k + 1 + all.peak, ..all }, n0, n, 0, ok) ==> scanned(
                b0,
                b,
                Cost { reads: c.reads + all.reads, cmps: c.cmps + all.cmps, peak: c.peak + 1 + all.peak, ..all },
                n0,
                n,
                0,
                ok,
            ),
{
}

/// Whether a row's primary key is past the upper bounds.
pub fn past_key(hi: &Vec<Value>, sc: &Schema, x: &Row) -> (r: bool)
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

/// The bill of a table's loop: what is left to pay (`rest`), and what the rows done have cost, one entry each included.
spec fn on_way(b0: Work, b: Work, more: Cost, rest: Cost, all: Cost, n0: nat, n: nat) -> bool {
    &&& n0 <= n
    &&& n - n0 <= b.reads - b0.reads
    &&& b0.reads <= b.reads
    &&& b.reads + rest.reads <= b0.reads + more.reads + all.reads
    &&& b.writes == b0.writes
    &&& all.writes == rest.writes == 0
    &&& b0.cmps <= b.cmps
    &&& b.cmps + rest.cmps <= b0.cmps + more.cmps + all.cmps
    &&& b.held == b0.held + (n - n0) + more.peak
    &&& rest.peak <= all.peak
    &&& b0.peak <= b.peak <= most(b0.peak, (b0.held + (n - n0) + more.peak + all.peak) as nat)
}

proof fn lemma_on_way(b0: Work, b: Work, b1: Work, more: Cost, c: Cost, rest: Cost, all: Cost, n0: nat, n: nat, n1: nat, ok: bool, one: nat)
    requires
        on_way(b0, b, more, then(Cost { reads: 1 + c.reads, ..c }, rest), all, n0, n),
        one <= 1,
        scanned(Work { reads: b.reads + 1, ..b }, b1, c, n, n1, one, ok),
    ensures
        ok ==> on_way(b0, b1, more, rest, all, n0, n1),
        !ok ==> spent(b0, b1, Cost { reads: more.reads + all.reads, cmps: more.cmps + all.cmps, peak: more.peak + all.peak, ..all }, 0, false),
{
}

/// Where the bill starts, and what it says at the end.
proof fn lemma_way_ends(b0: Work, b: Work, more: Cost, all: Cost, n0: nat, n: nat)
    requires
        all.writes == 0,
    ensures
        n == n0 && b0.reads <= b.reads <= b0.reads + more.reads && b.writes == b0.writes && b0.cmps <= b.cmps <= b0.cmps + more.cmps && b.held == b0.held
            + more.peak && b0.peak <= b.peak <= most(b0.peak, b0.held + more.peak) ==> on_way(b0, b, more, all, all, n0, n),
        on_way(b0, b, more, free_of_charge(), all, n0, n) ==> {
            &&& n0 <= n
            &&& n - n0 <= b.reads - b0.reads
            &&& b.held >= more.peak
            &&& scanned(
                b0,
                Work { held: (b.held - more.peak) as nat, ..b },
                Cost { reads: more.reads + all.reads, cmps: more.cmps + all.cmps, peak: more.peak + all.peak, writes: 0 },
                n0,
                n,
                0,
                true,
            )
            &&& on_way(b0, Work { reads: b.reads + 1, ..b }, Cost { reads: more.reads + 1, ..more }, free_of_charge(), all, n0, n)
        },
        on_way(b0, b, more, free_of_charge(), all, n0, n) ==> on_way(b0, b, Cost { reads: more.reads + 1, ..more }, free_of_charge(), all, n0, n),
{
}

/// An entry that could not be read.
proof fn lemma_way_fails(b0: Work, b: Work, more: Cost, rest: Cost, all: Cost, n0: nat, n: nat)
    requires
        on_way(b0, b, more, rest, all, n0, n),
    ensures
        spent(
            b0,
            Work { reads: b.reads + 1, ..b },
            Cost { reads: more.reads + 1 + all.reads, cmps: more.cmps + all.cmps, peak: more.peak + all.peak, writes: 0 },
            0,
            false,
        ),
        rest.reads >= 1 ==> spent(
            b0,
            Work { reads: b.reads + 1, ..b },
            Cost { reads: more.reads + all.reads, cmps: more.cmps + all.cmps, peak: more.peak + all.peak, writes: 0 },
            0,
            false,
        ),
{
}

/// `scan_table` by the primary key.
#[verifier::spinoff_prover]
fn scan_pk<M: OrderedMap>(
    m: &mut Meter<M>,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    p: &Path,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<STable>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_tables(tabs@, db).skip(d as int),
        p.ix is None,
        p.hi@.len() <= ts[0].schema.pk.len(),
    ensures
        final(m).base() == old(m).base(),
        scanned(
            old(m).work(),
            final(m).work(),
            by_pk_cost(rows_cost(q@, old(s).acc(), vals(old(row)@), wanted(p@, ts[0].schema, ts[0].rows), ts)),
            old(s).rows@.len(),
            final(s).rows@.len(),
            0,
            r is Ok,
        ),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), wanted(p@, ts[0].schema, ts[0].rows), rows_of(ts)))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 0nat,
{
    hide(table_wf);
    hide(schema_wf);
    hide(row_ok);
    hide(sorted_rows);
    hide(steps);
    hide(cross_rows);
    hide(cross);
    hide(scan_at);
    hide(past);
    hide(from_there);
    hide(scan_cost);
    hide(rows_cost);
    hide(wanted);
    hide(on_way);
    let ghost w = vals(row@);
    let ghost acc0 = s.acc();
    let ghost b0 = m.work();
    let ghost n0 = s.rows@.len();
    let t = &tabs[d];
    let ghost n = t.name@;
    let ghost rs = db[n].rows;
    let ghost sc = db[n].schema;
    let ghost rt = rows_of(ts);
    proof {
        assert(tab_ok(tabs@[d as int], db));
        lemma_tables(tabs@, db, d as int);
        lemma_tables(tabs@, db, d + 1);
        lemma_ready_wf(*m, db, n);
    }
    let mut from = copy_bytes(t.head.as_slice());
    push_vals(&mut from, &p.lo);
    let mut to = copy_bytes(t.head.as_slice());
    push_vals(&mut to, &p.hi);
    let mut cur = Cursor::new(from, cap_exec(to.as_slice()));
    let ghost sel = wanted(p@, sc, rs);
    let ghost want = steps(q@, acc0, cross_rows(w, sel, rt));
    let ghost all = rows_cost(q@, acc0, w, sel, ts);
    let ghost more = Cost { peak: 1, ..free_of_charge() };
    let ghost mut i = lemma_scan_from(db, n, p@);
    let ghost view0 = m.view();
    let ghost bill = by_pk_cost(rows_cost(q@, acc0, w, wanted(p@, ts[0].schema, ts[0].rows), ts));
    let ghost row0 = row@;
    proof {
        lemma_scan_free(q@, acc0, w, sel, ts);
    }
    let at_hand = m.take(Ghost(1));  // for the row that is read
    proof {
        lemma_way_ends(b0, m.work(), more, all, n0, n0);
    }
    loop
        invariant_except_break
            scan_at(db, n, cur.at(), i),
            on_way(b0, m.work(), more, rows_cost(q@, s.acc(), w, wanted(p@, sc, rs.skip(i)), ts), all, n0, s.rows@.len()),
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
            ts.skip(1) == tab_tables(tabs@, db).skip(d + 1),
            rt == rows_of(ts),
            rt.skip(1) == rows_of(ts.skip(1)),
            rt.skip(1) == tab_rows(tabs@, db).skip(d + 1),
            row@ == row0,
            w == vals(row0),
            p.hi@.len() <= sc.pk.len(),
            wide(s.rows@, q.out@.len()),
            cur.good(view0),
            cur.to() == cap(head(true, n) + enc_vals(vals(p.hi@))),
            from_there(p@, sc, rs, i),
            steps(q@, s.acc(), cross_rows(w, wanted(p@, sc, rs.skip(i)), rt)) == want,
            more == (Cost { peak: 1, ..free_of_charge() }),
            all.writes == 0,
            b0 == old(m).work(),
            n0 == old(s).rows@.len(),
            bill == by_pk_cost(rows_cost(q@, old(s).acc(), vals(old(row)@), wanted(p@, ts[0].schema, ts[0].rows), ts)),
            bill == (Cost { reads: 1 + all.reads, cmps: more.cmps + all.cmps, peak: more.peak + all.peak, writes: 0 }),
        ensures
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == view0,
            row@ == row0,
            wide(s.rows@, q.out@.len()),
            s.acc() == want,
            on_way(b0, m.work(), Cost { reads: 1, ..more }, free_of_charge(), all, n0, s.rows@.len()),
        decreases rs.len() - i,
    {
        let ghost sel_i = wanted(p@, sc, rs.skip(i));
        proof {
            lemma_there(p@, sc, rs, i);
        }
        if full_exec(q, s) {
            proof {
                lemma_steps_full(q@, s.acc(), cross_rows(w, sel_i, rt));
                lemma_no_cost(q@, s.acc(), w, sel_i, ts);
                lemma_way_ends(b0, m.work(), more, all, n0, s.rows@.len());
            }
            break;
        }
        let ghost b = m.work();
        proof {
            lemma_way_ends(b0, b, more, all, n0, s.rows@.len());
            lemma_way_fails(b0, b, more, rows_cost(q@, s.acc(), w, sel_i, ts), all, n0, s.rows@.len());
        }
        match next_row(m, &t.head, &mut cur, Ghost(n), Ghost(i), Ghost(db)) {
            Err(e) => return Err(e),
            Ok(None) => {
                proof {
                    if i < rs.len() {
                        lemma_cap_past(head(true, n), vals(p.hi@), key_of(sc, rs[i]));
                    }
                    lemma_no_rows(q@, s.acc(), w, sel_i, rt);
                    lemma_no_cost(q@, s.acc(), w, sel_i, ts);
                }
                break;
            },
            Ok(Some((_, x))) => {
                if past_key(&p.hi, &t.schema, &x) {
                    proof {
                        lemma_no_rows(q@, s.acc(), w, sel_i, rt);
                        lemma_no_cost(q@, s.acc(), w, sel_i, ts);
                    }
                    break;
                }
                let ghost sel_j = wanted(p@, sc, rs.skip(i + 1));
                let ghost a = s.acc();
                let ghost n1 = s.rows@.len();
                proof {
                    assert(sel_i[0] == rs[i]);
                    assert(sel_i.skip(1) =~= sel_j);
                    assert(sel_i.skip(0) =~= sel_i);
                    lemma_scan_step(q@, a, w, sel_i, 0, rt);
                    lemma_row_cost(q@, a, w, sel_i, 0, ts);
                }
                let r = scan_row(m, q, s, tabs, d + 1, row, x, Ghost(db));
                proof {
                    let c = scan_cost(q@, a, w + rs[i], ts.skip(1));
                    let one = if d + 1 == tabs@.len() { 1nat } else { 0nat };
                    let rest = rows_cost(q@, steps(q@, a, cross(w + rs[i], rt.skip(1))), w, sel_j, ts);
                    lemma_on_way(b0, b, m.work(), more, c, rest, all, n0, n1, s.rows@.len(), r is Ok, one);
                }
                match r {
                    Ok(_) => {},
                    Err(e) => return Err(e),
                }
                proof {
                    i = i + 1;
                }
            },
        }
    }
    proof {
        lemma_way_ends(b0, m.work(), Cost { reads: 1, ..more }, all, n0, s.rows@.len());
    }
    m.give(at_hand);
    Ok(())
}

/// The rows with the keys `ks`, which are those of `sel`, and all that comes with them.
#[verifier::spinoff_prover]
fn scan_keys<M: OrderedMap>(
    m: &mut Meter<M>,
    q: &Stage,
    s: &mut Sink,
    tabs: &Vec<Tab>,
    d: usize,
    row: &mut Row,
    ks: Pile<Row>,
    Ghost(sel): Ghost<Seq<SRow>>,
    Ghost(db): Ghost<SDb>,
    Ghost(ts): Ghost<Seq<STable>>,
) -> (r: Result<(), M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        d < tabs@.len() <= usize::MAX,
        wide(old(s).rows@, q.out@.len()),
        ts == tab_tables(tabs@, db).skip(d as int),
        rows(ks@) == keys_of(ts[0].schema, sel),
        rows_in(sel, ts[0].rows),
        old(m).work().held >= sel.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let b0 = old(m).work();
            let all = rows_cost(q@, old(s).acc(), vals(old(row)@), sel, ts);
            &&& all.writes == 0
            &&& scanned(
                Work { held: (b0.held - sel.len()) as nat, ..b0 },
                final(m).work(),
                Cost { peak: sel.len() + 1 + all.peak, ..all },
                old(s).rows@.len(),
                final(s).rows@.len(),
                0,
                r is Ok,
            )
        }),
        match r {
            Ok(_) => {
                &&& ready(*final(m), db)
                &&& final(m).view() == old(m).view()
                &&& final(row)@ == old(row)@
                &&& wide(final(s).rows@, q.out@.len())
                &&& final(s).acc() == steps(q@, old(s).acc(), cross_rows(vals(old(row)@), sel, rows_of(ts)))
            },
            Err(_) => broken(*final(m)),
        },
    decreases tabs@.len() - d, 0nat,
{
    hide(schema_wf);
    hide(row_ok);
    hide(sorted_rows);
    hide(steps);
    hide(cross_rows);
    hide(cross);
    hide(scan_cost);
    hide(rows_cost);
    hide(on_way);
    hide(rows_in);
    let ghost w = vals(row@);
    let ghost acc0 = s.acc();
    let ghost n0 = s.rows@.len();
    let t = &tabs[d];
    let ghost n = t.name@;
    let ghost rs = db[n].rows;
    let ghost sc = db[n].schema;
    let ghost rt = rows_of(ts);
    let ghost view0 = m.view();
    let ghost row0 = row@;
    proof {
        assert(tab_ok(tabs@[d as int], db));
        lemma_tables(tabs@, db, d as int);
        lemma_tables(tabs@, db, d + 1);
        lemma_ready_wf(*m, db, n);
    }
    let ghost want = steps(q@, acc0, cross_rows(w, sel, rt));
    let ghost all = rows_cost(q@, acc0, w, sel, ts);
    let ghost more = Cost { peak: sel.len() + 1, ..free_of_charge() };
    let ghost b1 = Work { held: (m.work().held - sel.len()) as nat, ..m.work() };
    proof {
        lemma_scan_free(q@, acc0, w, sel, ts);
        assert(rows(ks@).len() == ks@.len());
        assert(keys_of(sc, sel).len() == sel.len());
    }
    let at_hand = m.take(Ghost(1));  // for the row that is read
    proof {
        lemma_way_ends(b1, m.work(), more, all, n0, n0);
    }
    let mut l = 0;
    assert(sel.skip(0) =~= sel);
    assert(rows(ks@).len() == ks@.len());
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
            ts.len() > 0,
            ts.skip(1) == tab_tables(tabs@, db).skip(d + 1),
            rt == rows_of(ts),
            rt.skip(1) == rows_of(ts.skip(1)),
            rt.skip(1) == tab_rows(tabs@, db).skip(d + 1),
            row@ == row0,
            w == vals(row0),
            wide(s.rows@, q.out@.len()),
            rows_in(sel, rs),
            rows(ks@) == keys_of(sc, sel),
            ks@.len() == sel.len(),
            l <= ks@.len(),
            steps(q@, s.acc(), cross_rows(w, sel.skip(l as int), rt)) == want,
            on_way(b1, m.work(), more, rows_cost(q@, s.acc(), w, sel.skip(l as int), ts), all, n0, s.rows@.len()),
            more == (Cost { peak: sel.len() + 1, ..free_of_charge() }),
            all.writes == 0,
            all == rows_cost(q@, old(s).acc(), vals(old(row)@), sel, ts),
            b1 == (Work { held: (old(m).work().held - sel.len()) as nat, ..old(m).work() }),
            n0 == old(s).rows@.len(),
        ensures
            full(q@, s.acc()) || l == ks@.len(),
        decreases ks@.len() - l,
    {
        if full_exec(q, s) {
            break;
        }
        let ghost a = s.acc();
        let ghost n1 = s.rows@.len();
        let ghost b = m.work();
        let ghost i = lemma_in_at(sel, rs, l as int);
        proof {
            lemma_scan_step(q@, a, w, sel, l as int, rt);
            lemma_row_cost(q@, a, w, sel, l as int, ts);
            lemma_way_fails(b1, b, more, rows_cost(q@, a, w, sel.skip(l as int), ts), all, n0, n1);
            assert(rows(ks@)[l as int] == vals(ks@[l as int]@));
        }
        let x = match fetch_row(m, &t.head, ks.at(l), Ghost(n), Ghost(i), Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let r = scan_row(m, q, s, tabs, d + 1, row, x, Ghost(db));
        proof {
            let c = scan_cost(q@, a, w + rs[i], ts.skip(1));
            let one = if d + 1 == tabs@.len() { 1nat } else { 0nat };
            let rest = rows_cost(q@, steps(q@, a, cross(w + rs[i], rt.skip(1))), w, sel.skip(l + 1), ts);
            lemma_on_way(b1, b, m.work(), more, c, rest, all, n0, n1, s.rows@.len(), r is Ok, one);
        }
        match r {
            Ok(_) => {},
            Err(e) => return Err(e),
        }
        l += 1;
    }
    proof {
        let sel_l = sel.skip(l as int);
        lemma_no_cost(q@, s.acc(), w, sel_l, ts);
        if full(q@, s.acc()) {
            lemma_steps_full(q@, s.acc(), cross_rows(w, sel_l, rt));
        } else {
            lemma_no_rows(q@, s.acc(), w, sel_l, rt);
        }
        lemma_way_ends(b1, m.work(), more, all, n0, s.rows@.len());
    }
    m.give(ks.free());
    m.give(at_hand);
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

/// The result of a stage over all of `tabs`. On an error of the statement the rows kept until then are in memory: no more than were
/// read.
#[verifier::spinoff_prover]
pub fn collect_scan<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, tabs: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Result<Pile<Row>, SqlErr>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
    ensures
        final(m).base() == old(m).base(),
        ({
            let ts = tab_tables(tabs@, db);
            let c = collect_cost(q@, ts);
            match r {
                Ok(Ok(v)) => v@.len() == given(q@, ts) && v@.len() == kept_of(q@, ts) && spent(old(m).work(), final(m).work(), c, v@.len(), true),
                Ok(Err(_)) => given(q@, ts) == 0 && spent(
                    old(m).work(),
                    final(m).work(),
                    Cost { peak: c.peak + kept_of(q@, ts), ..c },
                    0,
                    true,
                ),
                Err(_) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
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
    assert(tab_tables(tabs@, db).skip(0) =~= tab_tables(tabs@, db));
    let ghost b0 = m.work();
    match scan(m, q, &mut s, tabs, 0, &mut row, Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(e),
    }
    let ghost n = s.rows@.len();
    assert(rows_of(tab_tables(tabs@, db)) =~= tab_rows(tabs@, db));
    assert(rows(s.rows@).len() == n);
    match s.done() {
        Ok(v) => Ok(Ok(v)),
        Err((e, places)) => {
            m.give(places);
            Ok(Err(e))
        },
    }
}

} // verus!
