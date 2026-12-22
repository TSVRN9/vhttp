//! The tables from the first LEFT, RIGHT or FULL JOIN on (`sem::join_steps`): each is joined to all the rows of those before it, which are in
//! memory, by one scan (`scan::scan`) for each of these rows.
use crate::bind::*;
use crate::eval::*;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::pile::*;
use crate::scan::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// The tables that the steps read.
pub open spec fn more_ok(more: Seq<Vec<Tab>>, steps: Seq<SStep>, db: SDb) -> bool {
    &&& more.len() == steps.len()
    &&& forall|i: int|
        0 <= i < more.len() ==> tabs_ok((#[trigger] more[i])@, db) && more[i]@.len() == 1 && more[i]@[0].name@ == steps[i].table
}

/// A stage that keeps the first `n` columns.
pub fn own_stage<'a>(pred: &XExpr<'a>, n: usize) -> (r: Stage<'a>)
    ensures
        r@ == (SStage { pred: rv(*pred), out: own_cols(n as nat), cap: None }),
{
    let mut out: Vec<XExpr> = Vec::new();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> rv(#[trigger] out@[j]) == RExpr::<Seq<u8>, Seq<SVal>>::Col(j as usize),
        decreases n - i,
    {
        out.push(RExpr::Col(i));
        i += 1;
    }
    assert(rvs(out@) =~= own_cols(n as nat));
    Stage { pred: crate::dml::copy_expr(pred), out, cap: None }
}

/// `w` followed by `n` NULLs.
pub fn padded(w: Row, n: usize) -> (r: Row)
    ensures
        vals(r@) == vals(w@) + nulls(n as nat),
{
    let mut r = w;
    let ghost l = w@.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            r@.len() == l + i,
            l == w@.len(),
            forall|j: int| 0 <= j < l ==> r@[j] == w@[j],
            forall|j: int| l <= j < l + i ==> (#[trigger] r@[j])@ == SVal::Null,
        decreases n - i,
    {
        r.push(Val::Null);
        i += 1;
    }
    assert(vals(r@) =~= vals(w@) + nulls(n as nat));
    r
}

/// The cost of one row's partners.
pub open spec fn mate_cost(w: SRow, s: SStep, db: SDb) -> Cost {
    scan_cost(step_stage(s), Ok(Seq::empty()), w, seq![db[s.table]])
}

/// Adds the row `w` with its partners to `out` (`sem::mates`).
#[verifier::spinoff_prover]
fn mates_exec<M: OrderedMap>(m: &mut Meter<M>, s: &Step, st: &Stage, tab: &Vec<Tab>, w: Row, out: &mut Pile<Row>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Result<(), SqlErr>, M::Error>)
    requires
        ready(*old(m), db),
        tabs_ok(tab@, db),
        tab@.len() == 1,
        tab@[0].name@ == s.table@,
        st@ == step_stage(s@),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = mate_cost(vals(w@), s@, db);
            let (w0, w1) = (old(m).work(), final(m).work());
            match r {
                Ok(Ok(_)) => {
                    let k = final(out)@.len() - old(out)@.len();
                    0 <= k <= c.reads + 1 && spent(w0, w1, c, k as nat, true)
                },
                Ok(Err(_)) => final(out)@ == old(out)@ && spent(w0, w1, Cost { peak: c.reads + c.peak, ..c }, 0, true),
                Err(_) => spent(w0, w1, c, 0, false),
            }
        }),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                Ok(_) => mates(vals(w@), s@, db) matches Ok(ms) && rows(final(out)@) == rows(old(out)@) + ms,
                Err(e) => mates(vals(w@), s@, db) == Err::<Seq<SRow>, SqlErr>(e),
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(scan_cost);
    hide(cross);
    hide(steps);
    hide(step_stage);
    let mut sink = Sink::new();
    let mut row = w;
    proof {
        assert(tab_ok(tab@[0], db));
        assert(tab_rows(tab@, db).skip(0) =~= seq![db[s.table@].rows]);
        assert(tab_tables(tab@, db).skip(0) =~= seq![db[s.table@]]);
    }
    match scan(m, st, &mut sink, tab, 0, &mut row, Ghost(db)) {
        Ok(_) => {},
        Err(e) => return Err(e),
    }
    let ghost n = sink.rows@.len();
    let found = match sink.done() {
        Err((e, places)) => {
            m.give(places);
            return Ok(Err(e));
        },
        Ok(v) => v,
    };
    assert(rows(found@).len() == n);
    let ghost o = out@;
    if s.left && found.len() == 0 {
        let Tracked(mut place) = m.take(Ghost(1));
        out.push(padded(row, s.width), Tracked(&mut place));
        assert(rows(out@) =~= rows(o) + seq![vals(w@) + nulls(s.width as nat)]);
    } else {
        let ghost f = found@;
        out.append(found);
        assert(rows(out@) =~= rows(o) + rows(f));
    }
    Ok(Ok(()))
}

proof fn lemma_mates_cost_part(ws: Seq<SRow>, i: int, s: SStep, db: SDb)
    requires
        0 <= i <= ws.len(),
    ensures
        within(mates_cost(ws.take(i), s, db), mates_cost(ws, s, db)),
    decreases ws.len(),
{
    hide(scan_cost);
    if i == ws.len() {
        assert(ws.take(i) =~= ws);
    } else {
        assert(ws.drop_last().take(i) =~= ws.take(i));
        lemma_mates_cost_part(ws.drop_last(), i, s, db);
    }
}

proof fn lemma_join_rows_err(ws: Seq<SRow>, i: int, s: SStep, db: SDb)
    requires
        0 <= i <= ws.len(),
        join_rows(ws.take(i), s, db) is Err,
    ensures
        join_rows(ws, s, db) == join_rows(ws.take(i), s, db),
    decreases ws.len(),
{
    hide(mates);
    if i == ws.len() {
        assert(ws.take(i) =~= ws);
    } else {
        assert(ws.drop_last().take(i) =~= ws.take(i));
        lemma_join_rows_err(ws.drop_last(), i, s, db);
    }
}

pub open spec fn within(a: Cost, b: Cost) -> bool {
    a.reads <= b.reads && a.writes <= b.writes && a.cmps <= b.cmps && a.peak <= b.peak
}

proof fn lemma_one_more(ws: Seq<SRow>, i: int, s: SStep, db: SDb)
    requires
        0 <= i < ws.len(),
    ensures
        mates_cost(ws.take(i + 1), s, db) == then(mates_cost(ws.take(i), s, db), mate_cost(ws[i], s, db)),
        join_rows(ws.take(i + 1), s, db) == match join_rows(ws.take(i), s, db) {
            Err(e) => Err(e),
            Ok(a) => match mates(ws[i], s, db) {
                Err(e) => Err(e),
                Ok(m) => Ok(a + m),
            },
        },
        within(mates_cost(ws.take(i + 1), s, db), mates_cost(ws, s, db)),
{
    hide(mates);
    hide(scan_cost);
    assert(ws.take(i + 1).drop_last() =~= ws.take(i));
    assert(ws.take(i + 1).last() == ws[i]);
    lemma_mates_cost_part(ws, i + 1, s, db);
}

/// The work of a step: `n0` rows go, `n1` come, and in between `c` was spent; `c.peak` counts both.
pub open spec fn swapped(a: Work, b: Work, c: Cost, n0: nat, n1: nat) -> bool {
    &&& spent(a, Work { held: a.held, ..b }, Cost { peak: 0, ..c }, 0, false)
    &&& b.held == a.held - n0 + n1
    &&& a.peak <= b.peak <= most(a.peak, (a.held - n0 + c.peak) as nat)
}

/// `sem::join_rows`. The rows `ws` go.
#[verifier::spinoff_prover]
fn join_rows_exec<M: OrderedMap>(m: &mut Meter<M>, ws: Pile<Row>, s: &Step, tab: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Result<Pile<Row>, SqlErr>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tab@, db),
        tab@.len() == 1,
        tab@[0].name@ == s.table@,
        old(m).work().held >= ws@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = partners_cost(rows(ws@), s@, db);
            match r {
                Ok(Ok(v)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), v@.len()),
                Ok(Err(_)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), 0),
                Err(_) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                Ok(v) => join_rows(rows(ws@), s@, db) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
                Err(e) => join_rows(rows(ws@), s@, db) == Err::<Seq<SRow>, SqlErr>(e),
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(scan_cost);
    hide(mates);
    hide(mates_cost);
    hide(join_rows);
    hide(tabs_ok);
    let ghost all = rows(ws@);
    let ghost w0 = m.work();
    let ghost n0 = ws@.len();
    let st = own_stage(&s.on, s.to);
    let mut out: Pile<Row> = Pile::new();
    let n = ws.len();
    let mut i = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        assert(rows(out@) =~= Seq::empty());
        reveal(join_rows);
        reveal(mates_cost);
    }
    while i < n
        invariant
            i <= n == ws@.len(),
            n0 == n,
            all == rows(ws@),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            w0 == old(m).work(),
            tabs_ok(tab@, db),
            tab@.len() == 1,
            tab@[0].name@ == s.table@,
            st@ == step_stage(s@),
            w0.held >= n0,
            join_rows(all.take(i as int), s@, db) == Ok::<Seq<SRow>, SqlErr>(rows(out@)),
            out@.len() <= i + mates_cost(all.take(i as int), s@, db).reads,
            spent(w0, m.work(), mates_cost(all.take(i as int), s@, db), out@.len(), true),
        decreases n - i,
    {
        proof {
            lemma_one_more(all, i as int, s@, db);
            assert(all[i as int] == vals(ws@[i as int]@));
        }
        let w = tail_row(ws.at(i));
        let ghost held = out@.len();
        match mates_exec(m, s, &st, tab, w, &mut out, Ghost(db))? {
            Err(e) => {
                proof {
                    lemma_join_rows_err(all, i + 1, s@, db);
                }
                m.give(out.free());
                m.give(ws.free());
                return Ok(Err(e));
            },
            Ok(_) => {},
        }
        i += 1;
    }
    assert(all.take(n as int) =~= all);
    assert(rows(out@).len() == out@.len());
    m.give(ws.free());
    Ok(Ok(out))
}

fn tail_row(r: &Row) -> (x: Row)
    ensures
        vals(x@) == vals(r@),
{
    let mut x: Row = Vec::with_capacity(r.len());
    let mut j = 0;
    while j < r.len()
        invariant
            j <= r@.len(),
            x@.len() == j,
            forall|i: int| 0 <= i < j ==> (#[trigger] x@[i])@ == r@[i]@,
        decreases r@.len() - j,
    {
        x.push(r[j].copy());
        j += 1;
    }
    assert(vals(x@) =~= vals(r@));
    x
}

/// `sem::join_step`. The rows `ws` go.
#[verifier::spinoff_prover]
fn join_step_exec<M: OrderedMap>(m: &mut Meter<M>, ws: Pile<Row>, s: &Step, tab: &Vec<Tab>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Result<Pile<Row>, SqlErr>,
    M::Error,
>)
    requires
        ready(*old(m), db),
        tabs_ok(tab@, db),
        tab@.len() == 1,
        tab@[0].name@ == s.table@,
        old(m).work().held >= ws@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = step_cost(rows(ws@), s@, db);
            match r {
                Ok(Ok(v)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), v@.len()),
                Ok(Err(_)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), 0),
                Err(_) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                Ok(v) => join_step(rows(ws@), s@, db) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
                Err(e) => join_step(rows(ws@), s@, db) == Err::<Seq<SRow>, SqlErr>(e),
            },
            Err(_) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(join_rows);
    hide(partners_cost);
    hide(alone_cost);
    hide(alone);
    hide(tabs_ok);
    match join_rows_exec(m, ws, s, tab, Ghost(db))? {
        Err(e) => Ok(Err(e)),
        Ok(a) => {
            assert(rows(a@).len() == a@.len());
            if s.right {
                Ok(Ok(crate::outer::alone_exec(m, a, s, tab, Ghost(db))?))
            } else {
                Ok(Ok(a))
            }
        },
    }
}

/// `sem::join_steps` from the `j`-th step on.
#[verifier::spinoff_prover]
pub fn join_steps_exec<M: OrderedMap>(m: &mut Meter<M>, ws: Pile<Row>, steps: &Vec<Step>, more: &Vec<Vec<Tab>>, j: usize, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Result<Pile<Row>, SqlErr>, M::Error>)
    requires
        ready(*old(m), db),
        more_ok(more@, stepsv(steps@), db),
        j <= steps@.len(),
        old(m).work().held >= ws@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = steps_cost(rows(ws@), stepsv(steps@).skip(j as int), db);
            match r {
                Ok(Ok(v)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), v@.len()) && v@.len() <= c.peak,
                Ok(Err(_)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), 0),
                Err(_) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(x) => ready(*final(m), db) && final(m).view() == old(m).view() && match x {
                Ok(v) => join_steps(rows(ws@), stepsv(steps@).skip(j as int), db) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
                Err(e) => join_steps(rows(ws@), stepsv(steps@).skip(j as int), db) == Err::<Seq<SRow>, SqlErr>(e),
            },
            Err(_) => broken(*final(m)),
        },
    decreases steps@.len() - j,
{
    hide(stores);
    hide(db_wf);
    hide(join_step);
    hide(step_cost);
    hide(tabs_ok);
    let ghost ss = stepsv(steps@).skip(j as int);
    if j == steps.len() {
        assert(ss.len() == 0);
        assert(rows(ws@).len() == ws@.len());
        Ok(Ok(ws))
    } else {
        proof {
            assert(ss[0] == steps@[j as int]@);
            assert(ss.skip(1) =~= stepsv(steps@).skip(j + 1));
            assert(tabs_ok(more@[j as int]@, db));
            assert(more@[j as int]@[0].name@ == stepsv(steps@)[j as int].table);
        }
        match join_step_exec(m, ws, &steps[j], &more[j], Ghost(db))? {
            Err(e) => Ok(Err(e)),
            Ok(v) => join_steps_exec(m, v, steps, more, j + 1, Ghost(db)),
        }
    }
}

} // verus!
