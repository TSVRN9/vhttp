//! `INSERT`, `UPDATE` and `DELETE` with `RETURNING`, proved equal to `sem::returning_sem`. The rows that the statement is about to
//! change are known before it writes, so what is given back is computed first: when that fails nothing has to be undone. It then
//! stays in memory while the statement runs, which is all that it costs.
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
use crate::exec::*;
use crate::inplace::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::nest::*;
use crate::pile::*;
use crate::query::*;
#[cfg(verus_only)]
use crate::reach::*;
use crate::refs::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::upsert::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

/// `sem::given_back` and `returning_sem` once the columns are bound.
pub open spec fn once_bound(s: SStmt, st: SStage, ns: Seq<Name>, args: SArgs, db: SDb) -> Res<(SDb, SOut)> {
    match touched(s, args, db) {
        Err(e) => Err(e),
        Ok(rs) => match collect(st, rs) {
            Err(e) => Err(e),
            Ok(out) => with_answer(sem_one(s, args, db), ns, out),
        },
    }
}

/// What the statement does, with the rows for an answer.
pub open spec fn with_answer(r: Res<(SDb, SOut)>, ns: Seq<Name>, out: Seq<SRow>) -> Res<(SDb, SOut)> {
    match r {
        Err(e) => Err(e),
        Ok((d, _)) => Ok((d, SOut::Returned(ns, out))),
    }
}

/// Every row is given back.
proof fn lemma_every(out: Seq<SRExpr>, rs: Seq<SRow>)
    ensures
        collect(SStage { pred: always(), out, cap: None }, rs) matches Ok(v) ==> v.len() == rs.len(),
    decreases rs.len(),
{
    let q = SStage { pred: always(), out, cap: None };
    if rs.len() > 0 {
        lemma_every(out, rs.drop_last());
        lemma_steps_last(q, Ok(Seq::empty()), rs);
    }
}

pub proof fn lemma_hits_filter(p: SRExpr, rs: Seq<SRow>)
    ensures
        rs.filter(|r: SRow| is_hit(p, r)) == hits(p, rs),
    decreases rs.len(),
{
    reveal(Seq::filter);
    if rs.len() > 0 {
        lemma_hits_filter(p, rs.drop_last());
    } else {
        assert(rs =~= Seq::empty());
    }
}

/// `k` more rows were in memory since `b0`.
pub open spec fn raised(b0: Work, k: nat) -> Work {
    Work { held: b0.held + k, ..b0 }
}

/// From `n` rows, or `2 * n` with those that they replace, `n` more were made: as if these had been there from the start.
proof fn lemma_raised(b0: Work, b1: Work, b2: Work, c: Cost, kept: nat, n: nat)
    requires
        spent(b0, b1, c, kept, true),
        n <= kept,
        b2 == (Work { held: b1.held + n, peak: b2.peak, ..b1 }),
        b1.peak <= b2.peak <= most(b1.peak, b1.held + n),
    ensures
        spent(raised(b0, n), b2, c, kept, true),
{
}

/// The end: the rows are the answer, unless the statement failed.
fn answer<M: OrderedMap>(
    m: &mut Meter<M>,
    r: Result<Out, DbErr<M::Error>>,
    ns: Vec<Vec<u8>>,
    out: Pile<Row>,
    Ghost(b0): Ghost<Work>,
    Ghost(c): Ghost<Cost>,
    Ghost(m0): Ghost<Meter<M>>,
    Ghost(want): Ghost<Res<(SDb, SOut)>>,
    Ghost(db): Ghost<SDb>,
) -> (x: Result<Out, DbErr<M::Error>>)
    requires
        want matches Ok(w) ==> w.1 is Count,
        ran(m0, *old(m), db, want, r),
        paid(raised(b0, out@.len()), old(m).work(), c, r),
    ensures
        final(m).base() == old(m).base(),
        ran(m0, *final(m), db, with_answer(want, names(ns@), rows(out@)), x),
        paid(b0, final(m).work(), Cost { peak: out@.len() + c.peak, ..c }, x),
{
    match r {
        Ok(_) => Ok(Out::Returned(ns, out.hand_over())),
        Err(DbErr::Store(e)) => Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            m.give(out.free());
            Err(DbErr::Sql(e))
        },
    }
}

/// What an INSERT does and costs, once its rows are known.
proof fn lemma_insert_known(s: SStmt, args: SArgs, db: SDb)
    requires
        s is Insert || s is InsertSelect,
        db.dom().contains(into_table(s)),
    ensures
        ({
            let n = into_table(s);
            let c = if s is Insert { free_of_charge() } else { proposed_cost(s, args, db) };
            touched(s, args, db) == proposed(s, args, db) && no_more(Cost { peak: 0, ..after(1, proposed_cost(s, args, db)) }, cost_one(s, args, db)) && match proposed(s, args, db) {
                Err(e) => sem_one(s, args, db) == Err::<(SDb, SOut), SqlErr>(e) && no_more(after(1, proposed_cost(s, args, db)), cost_one(s, args, db)),
                Ok(new) => {
                    let k = new.len();
                    let a = Cost { peak: k + c.peak, ..then(c, insert_cost(db[n].schema, k)) };
                    &&& sem_one(s, args, db) == out_count(checked(inserted(db, n, new)))
                    &&& cost_one(s, args, db) == after(1, ended(a, inserted(db, n, new), n, k, k, Seq::empty(), 0))
                    &&& no_more(after(1, a), cost_one(s, args, db))
                },
            }
        }),
{
    hide(sem_one);
    hide(insert_all);
    lemma_touched_put(s, args, db);
    reveal(proposed);
    reveal(proposed_cost);
    match s {
        SStmt::Insert { table, cols, rows } => {
            lemma_sem_insert(table, cols, rows, args, db);
            lemma_cost_insert(table, cols, rows, args, db);
            lemma_insert_ends(table, cols, rows, args, db);
            lemma_plan_len(db[table], table, cols, rows, args);
            reveal(ended);
        },
        SStmt::InsertSelect { table, cols, q } => {
            lemma_sem_insert_select(table, cols, q, args, db);
            lemma_cost_insert_select(table, cols, q, args, db);
            lemma_insert_select_ends(table, cols, q, args, db);
            reveal(ended);
        },
        _ => {},
    }
}

/// The rows were not to be had: the store failed, or one is wrong.
proof fn lemma_no_rows(b0: Work, b1: Work, s: SStmt, args: SArgs, db: SDb, ok: bool)
    requires
        s is Insert || s is InsertSelect,
        db.dom().contains(into_table(s)),
        spent(Work { reads: b0.reads + 1, ..b0 }, b1, proposed_cost(s, args, db), 0, ok),
        ok ==> proposed(s, args, db) is Err,
    ensures
        spent(b0, b1, returning_cost(s, args, db), 0, ok),
{
    hide(insert_cost);
    hide(checked);
    hide(inserted);
    hide(bind_update);
    hide(sem_one);
    hide(insert_all);
    hide(ended);
    lemma_insert_known(s, args, db);
    reveal(returning_cost);
}

/// The rows were had, and as many made of them to give back.
proof fn lemma_rows_had(b0: Work, b1: Work, b2: Work, s: SStmt, args: SArgs, db: SDb, n: nat)
    requires
        s is Insert || s is InsertSelect,
        spent(Work { reads: b0.reads + 1, ..b0 }, b1, proposed_cost(s, args, db), n, true),
        s is Insert ==> spent(Work { reads: b0.reads + 1, ..b0 }, b1, free_of_charge(), n, true),
        b2 == (Work { held: b1.held + n, peak: b2.peak, ..b1 }),
        b1.peak <= b2.peak <= most(b1.peak, b1.held + n),
    ensures
        spent(raised(b0, n), b2, after(1, if s is Insert { free_of_charge() } else { proposed_cost(s, args, db) }), n, true),
{
    let c = if s is Insert { free_of_charge() } else { proposed_cost(s, args, db) };
    assert(spent(b0, b1, after(1, c), n, true));
    lemma_raised(b0, b1, b2, after(1, c), n, n);
}

/// The rows were had, but what is given back failed on one of them.
proof fn lemma_not_given(b0: Work, b1: Work, b2: Work, s: SStmt, args: SArgs, db: SDb, n: nat)
    requires
        s is Insert || s is InsertSelect,
        db.dom().contains(into_table(s)),
        proposed(s, args, db) matches Ok(new) && new.len() == n,
        spent(Work { reads: b0.reads + 1, ..b0 }, b1, proposed_cost(s, args, db), n, true),
        s is Insert ==> spent(Work { reads: b0.reads + 1, ..b0 }, b1, free_of_charge(), n, true),
        b2 == (Work { held: b1.held, peak: b2.peak, ..b1 }),
        b1.peak <= b2.peak <= most(b1.peak, b1.held + n),
    ensures
        b2.held >= n,
        spent(b0, Work { held: (b2.held - n) as nat, ..b2 }, returning_cost(s, args, db), 0, true),
{
    hide(insert_cost);
    hide(checked);
    hide(inserted);
    hide(sem_one);
    hide(insert_all);
    hide(ended);
    lemma_insert_known(s, args, db);
    reveal(returning_cost);
}

proof fn lemma_insert_touches(s: SStmt, args: SArgs, db: SDb)
    requires
        s is Insert || s is InsertSelect,
        db.dom().contains(into_table(s)),
    ensures
        touched(s, args, db) == proposed(s, args, db),
        proposed(s, args, db) matches Err(e) ==> sem_one(s, args, db) == Err::<(SDb, SOut), SqlErr>(e),
{
    hide(checked);
    hide(inserted);
    hide(sem_one);
    lemma_insert_known(s, args, db);
}

/// The rows `new` of an INSERT are put in, and `out` is given back, which was made of them.
#[verifier::spinoff_prover]
fn back_put<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: Schema,
    new: Pile<Row>,
    out: Pile<Row>,
    ns: Vec<Vec<u8>>,
    Ghost(s): Ghost<SStmt>,
    Ghost(st): Ghost<SStage>,
    Ghost(args): Ghost<SArgs>,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        s is Insert || s is InsertSelect,
        table@ == into_table(s),
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        proposed(s, args, db) == Ok::<Seq<SRow>, SqlErr>(rows(new@)),
        collect(st, rows(new@)) == Ok::<Seq<SRow>, SqlErr>(rows(out@)),
        wide(new@, sc@.cols.len()),
        out@.len() == new@.len(),
        spent(
            raised(b0, new@.len()),
            old(m).work(),
            after(1, if s is Insert { free_of_charge() } else { proposed_cost(s, args, db) }),
            new@.len(),
            true,
        ),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(s, st, names(ns@), args, db), r),
        paid(b0, final(m).work(), returning_cost(s, args, db), r),
{
    hide(schema_wf);
    hide(table_wf);
    hide(insert_cost);
    hide(checked);
    hide(inserted);
    hide(sem_one);
    hide(collect);
    let ghost m0 = *m;
    let ghost n = table@;
    let ghost k = new@.len();
    let ghost c = if s is Insert { free_of_charge() } else { proposed_cost(s, args, db) };
    proof {
        reveal(returning_cost);
        lemma_insert_known(s, args, db);
        lemma_table_at(db, n);
        assert(rows(new@).len() == k);
    }
    let r = put_new(m, table, &sc, new, Ghost(raised(b0, k)), Ghost(c), Ghost(db));
    answer(m, r, ns, out, Ghost(b0), Ghost(cost_one(s, args, db)), Ghost(m0), Ghost(sem_one(s, args, db)), Ghost(db))
}

/// INSERT with the schema at hand, which was read since `b0`.
#[verifier::spinoff_prover]
fn back_insert<M: OrderedMap>(
    m: &mut Meter<M>,
    q: &Stmt,
    table: &Vec<u8>,
    sc: Schema,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    args: Args,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        q@ is Insert || q@ is InsertSelect,
        table@ == into_table(q@),
        st@.pred == always(),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(q@, st@, names(ns@), args@, db), r),
        paid(b0, final(m).work(), returning_cost(q@, args@, db), r),
{
    hide(schema_wf);
    hide(bind_update);
    hide(sem_one);
    hide(collect);
    let ghost m0 = *m;
    let ghost s = q@;
    proof {
        lemma_insert_touches(s, args@, db);
    }
    let new = proposed_exec(m, &sc, q, args, Ghost(db));
    let ghost b1 = m.work();
    let new = match new {
        Err(e) => {
            proof {
                lemma_no_rows(b0, b1, s, args@, db, e is Sql);
            }
            return Err(e);
        },
        Ok(x) => x,
    };
    let out = match collect_exec(m, st, new.all()) {
        Err(e) => {
            let ghost b2 = m.work();
            m.give(new.free());
            proof {
                lemma_not_given(b0, b1, b2, s, args@, db, new@.len());
            }
            return Err(DbErr::Sql(e));
        },
        Ok(x) => x,
    };
    proof {
        lemma_every(st@.out, rows(new@));
        assert(st@ == SStage { pred: always(), out: st@.out, cap: None });
        lemma_rows_had(b0, b1, m.work(), s, args@, db, new@.len());
    }
    back_put(m, table, sc, new, out, ns, Ghost(s), Ghost(st@), Ghost(args@), Ghost(b0), Ghost(db))
}

/// What an INSERT .. ON CONFLICT does and costs, once it is bound.
proof fn lemma_upsert_known(src: SStmt, on: SOn, args: SArgs, db: SDb)
    requires
        db.dom().contains(into_table(src)),
    ensures
        ({
            let s = SStmt::Upsert { src: Box::new(src), on };
            let n = into_table(src);
            match bind_on(db[n], n, on, args) {
                Err(e) => touched(s, args, db) == Err::<Seq<SRow>, SqlErr>(e) && cost_one(s, args, db) == after(1, free_of_charge()),
                Ok(cs) => match proposed(src, args, db) {
                    Err(e) => touched(s, args, db) == Err::<Seq<SRow>, SqlErr>(e) && cost_one(s, args, db) == after(1, proposed_cost(src, args, db)),
                    Ok(new) => {
                        let c = proposed_cost(src, args, db);
                        let d = then_up(up_cost(db[n], n, new, on.act, cs, args), up_ends(db, n, new, on.act, cs, args));
                        &&& cost_one(s, args, db) == after(1, Cost { peak: c.peak + new.len() + d.peak, ..then(c, d) })
                        &&& touched(s, args, db) == match up_all(db[n], n, new, on.act, cs, args) {
                            Err(e) => Err::<Seq<SRow>, SqlErr>(e),
                            Ok(_) => Ok(up_wrote(db[n], n, new, on.act, cs, args)),
                        }
                        &&& sem_one(s, args, db) == match up_checked(db, n, new, on.act, cs, args) {
                            Err(e) => Err::<(SDb, SOut), SqlErr>(e),
                            Ok((rs, k)) => Ok((with_rows(db, n, rs), SOut::Count(k))),
                        }
                    },
                },
            }
        }),
{
    hide(sem_one);
    hide(checked);
    let n = into_table(src);
    lemma_touched_upsert(src, on, args, db);
    lemma_sem_upsert(src, on, args, db);
    lemma_cost_upsert(src, on, args, db);
    lemma_not_bound(src, on, args, db);
    if let Ok(cs) = bind_on(db[n], n, on, args) {
        lemma_bound(src, on, cs, args, db);
    }
}

/// INSERT .. ON CONFLICT. Which rows it puts in is known only when all are, so here the rows are given back at the end, and undone
/// when that fails.
#[verifier::spinoff_prover]
fn back_upsert<M: OrderedMap>(
    m: &mut Meter<M>,
    src: &Box<Stmt>,
    on: &OnConflict,
    table: &Vec<u8>,
    sc: Schema,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    args: Args,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        table@ == into_table(src@),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(SStmt::Upsert { src: Box::new(stmtv(**src)), on: on@ }, st@, names(ns@), args@, db), r),
        paid(b0, final(m).work(), returning_cost(SStmt::Upsert { src: Box::new(stmtv(**src)), on: on@ }, args@, db), r),
{
    hide(sem_one);
    hide(collect);
    hide(schema_wf);
    hide(table_wf);
    let ghost sv = src@;
    let ghost n = table@;
    let ghost s = SStmt::Upsert { src: Box::new(sv), on: on@ };
    proof {
        reveal(returning_cost);
        lemma_upsert_known(sv, on@, args@, db);
        lemma_table_at(db, n);
    }
    let cs = match bind_on_exec(&sc, table, on, args, Ghost(db[n])) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    let new = match proposed_exec(m, &sc, src, args, Ghost(db)) {
        Err(e) => return Err(e),
        Ok(x) => x,
    };
    proof {
        assert(rows(new@).len() == new@.len());
    }
    match put_all(m, table, sc, new, on, &cs, args, Some(st), Ghost(db)) {
        Ok((_, back)) => Ok(Out::Returned(ns, back.hand_over())),
        Err(e) => Err(e),
    }
}

/// What an UPDATE does and costs, once it is bound.
proof fn lemma_update_known(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
        db.dom().contains(table),
    ensures
        ({
            let s = SStmt::Update { table, sets, wher };
            let t = db[table];
            match bind_update(t, table, sets, wher, args) {
                Err(e) => touched(s, args, db) == Err::<Seq<SRow>, SqlErr>(e) && cost_one(s, args, db) == after(1, free_of_charge()),
                Ok((p, o)) => {
                    &&& touched(s, args, db) == collect(SStage { pred: p, out: o, cap: None }, t.rows)
                    &&& sem_one(s, args, db) == out_count(checked(updated(db, table, p, o)))
                    &&& cost_one(s, args, db) == after(1, update_ends(t, table, p, o, db))
                    &&& no_more(update_cost(t, p, o), update_ends(t, table, p, o, db))
                },
            }
        }),
{
    hide(sem_one);
    hide(bind_update);
    hide(collect);
    hide(update_cost);
    lemma_touched_update(table, sets, wher, args, db);
    lemma_sem_update(table, sets, wher, args, db);
    lemma_cost_update(table, sets, wher, args, db);
    reveal(update_ends);
    reveal(ended);
}

proof fn lemma_delete_known(table: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
        db.dom().contains(table),
    ensures
        ({
            let s = SStmt::Delete { table, wher };
            let t = db[table];
            match bind_cond(wher, Cx { scope: scope_of(table, t.schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
                Err(e) => touched(s, args, db) == Err::<Seq<SRow>, SqlErr>(e) && cost_one(s, args, db) == after(1, free_of_charge()),
                Ok(w) => {
                    &&& touched(s, args, db) == match collect(SStage { pred: w.e, out: Seq::empty(), cap: None }, t.rows) {
                        Err(e) => Err::<Seq<SRow>, SqlErr>(e),
                        Ok(_) => Ok(hits(w.e, t.rows)),
                    }
                    &&& sem_one(s, args, db) == out_count(settled(deleted(db, table, w.e)))
                    &&& cost_one(s, args, db) == after(1, delete_ends(t, table, w.e, db))
                    &&& no_more(delete_cost(t, w.e), delete_ends(t, table, w.e, db))
                },
            }
        }),
{
    hide(sem_one);
    hide(bind_cond);
    hide(collect);
    hide(delete_cost);
    let t = db[table];
    lemma_touched_delete(table, wher, args, db);
    lemma_sem_delete(table, wher, args, db);
    lemma_cost_delete(table, wher, args, db);
    if let Ok(w) = bind_cond(wher, Cx { scope: scope_of(table, t.schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
        lemma_hits_filter(w.e, t.rows);
    }
    reveal(delete_ends);
    reveal(ended_gone);
}

/// What was read for an UPDATE or DELETE costs no more than all of it, whose rows are `n`.
proof fn lemma_read_only(b0: Work, b1: Work, t: STable, p: SRExpr, o: Seq<SRExpr>, n: nat)
    requires
        spent(Work { reads: b0.reads + 1, ..b0 }, b1, collect_cost(pick_stage(p, o, t.schema.cols.len()), seq![t]), 2 * n, true),
        n == kept_of(pick_stage(p, o, t.schema.cols.len()), seq![t]),
        n == given(pick_stage(p, o, t.schema.cols.len()), seq![t]),
    ensures
        spent(b0, Work { held: b0.held, ..b1 }, after(1, update_cost(t, p, o)), 0, true),
        o.len() == 0 ==> spent(b0, Work { held: b0.held, ..b1 }, after(1, delete_cost(t, p)), 0, true),
        update_cost(t, p, o).peak >= 2 * n,
        o.len() == 0 ==> delete_cost(t, p).peak >= 2 * n,
{
    hide(given);
    hide(kept_of);
    hide(scan_cost);
    let st = pick_stage(p, o, t.schema.cols.len());
    assert(collect_cost(st, seq![t]).writes == 0) by {
        lemma_scan_most(st, Ok(Seq::empty()), Seq::empty(), seq![t]);
    }
    let e = 1 + t.schema.idx.len();
    assert(given(st, seq![t]) * e >= 0) by (nonlinear_arith);
    assert(given(st, seq![t]) * t.schema.idx.len() >= 0) by (nonlinear_arith);
    assert(o.len() == 0 ==> o =~= Seq::empty());
}

/// What costs no more than a part `c` of the statement costs no more than it does with RETURNING.
proof fn lemma_back_costs(b0: Work, b2: Work, s: SStmt, args: SArgs, db: SDb, c: Cost, d: Cost, ok: bool)
    requires
        spent(b0, b2, after(1, c), 0, ok),
        no_more(c, d),
        cost_one(s, args, db) == after(1, d),
    ensures
        spent(b0, b2, returning_cost(s, args, db), 0, ok),
{
    reveal(returning_cost);
}

/// The rows of an UPDATE or DELETE were read, but what is given back failed on one of the `n`.
proof fn lemma_none_back(b0: Work, b2: Work, b3: Work, s: SStmt, args: SArgs, db: SDb, c: Cost, d: Cost, n: nat)
    requires
        spent(b0, Work { held: b0.held, ..b2 }, after(1, c), 0, true),
        c.peak >= 2 * n,
        b2.held == b0.held + 2 * n,
        b3 == (Work { peak: b3.peak, ..b2 }),
        b2.peak <= b3.peak <= most(b2.peak, b2.held + n),
        touched(s, args, db) matches Ok(rs) && rs.len() == n,
        no_more(c, d),
        cost_one(s, args, db) == after(1, d),
    ensures
        spent(b0, Work { held: b0.held, ..b3 }, returning_cost(s, args, db), 0, true),
{
    reveal(returning_cost);
}

/// UPDATE, bound. The new rows are given back.
#[verifier::spinoff_prover]
fn back_update<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: Schema,
    pred: XExpr,
    out: Vec<XExpr>,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    Ghost(s): Ghost<SStmt>,
    Ghost(args): Ghost<SArgs>,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ({
            let t = db[table@];
            &&& touched(s, args, db) == collect(SStage { pred: rv(pred), out: rvs(out@), cap: None }, t.rows)
            &&& sem_one(s, args, db) == out_count(checked(updated(db, table@, rv(pred), rvs(out@))))
            &&& cost_one(s, args, db) == after(1, update_ends(t, table@, rv(pred), rvs(out@), db))
            &&& no_more(update_cost(t, rv(pred), rvs(out@)), update_ends(t, table@, rv(pred), rvs(out@), db))
        }),
        out@.len() == sc@.cols.len(),
        st@.pred == always(),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(s, st@, names(ns@), args, db), r),
        paid(b0, final(m).work(), returning_cost(s, args, db), r),
{
    hide(checked);
    hide(updated);
    hide(sem_one);
    hide(schema_wf);
    hide(update_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    let ghost m0 = *m;
    let ghost n = table@;
    let ghost p = rv(pred);
    let ghost o = rvs(out@);
    let ghost b1 = m.work();
    proof {
        reveal(returning_cost);
    }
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
    proof {
        lemma_read_only(b0, b2, db[n], p, o, new@.len());
    }
    let back = match collect_exec(m, st, new.all()) {
        Err(e) => {
            m.give(old.free());
            m.give(new.free());
            return Err(DbErr::Sql(e));
        },
        Ok(x) => x,
    };
    proof {
        lemma_every(st@.out, rows(new@));
        assert(st@ == SStage { pred: always(), out: st@.out, cap: None });
        lemma_raised(b1, b2, m.work(), collect_cost(pick_stage(p, o, db[n].schema.cols.len()), seq![db[n]]), 2 * new@.len(), new@.len());
    }
    let ghost k = back@.len();
    let r = finish_update(m, table, tabs, new, old, look, still, Ghost(p), Ghost(o), Ghost(raised(b0, k)), Ghost(db));
    answer(m, r, ns, back, Ghost(b0), Ghost(cost_one(s, args, db)), Ghost(m0), Ghost(sem_one(s, args, db)), Ghost(db))
}

/// The rows `gone` go, and `back` is given back, which was made of them.
#[verifier::spinoff_prover]
fn delete_back<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    tabs: Vec<Tab>,
    new: Pile<Row>,
    gone: Pile<Row>,
    back: Pile<Row>,
    ns: Vec<Vec<u8>>,
    Ghost(p): Ghost<SRExpr>,
    Ghost(s): Ghost<SStmt>,
    Ghost(st): Ghost<SStage>,
    Ghost(args): Ghost<SArgs>,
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
        touched(s, args, db) == Ok::<Seq<SRow>, SqlErr>(rows(gone@)),
        sem_one(s, args, db) == out_count(settled(deleted(db, table@, p))),
        cost_one(s, args, db) == after(1, delete_ends(db[table@], table@, p, db)),
        collect(st, rows(gone@)) == Ok::<Seq<SRow>, SqlErr>(rows(back@)),
        back@.len() == new@.len(),
        spent(
            Work { reads: b0.reads + 1, ..raised(b0, new@.len()) },
            old(m).work(),
            collect_cost(pick_stage(p, Seq::empty(), db[table@].schema.cols.len()), seq![db[table@]]),
            2 * new@.len(),
            true,
        ),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(s, st, names(ns@), args, db), r),
        paid(b0, final(m).work(), returning_cost(s, args, db), r),
{
    hide(checked);
    hide(deleted);
    hide(sem_one);
    hide(schema_wf);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    let ghost m0 = *m;
    let ghost k = back@.len();
    proof {
        reveal(returning_cost);
        assert(rows(gone@).len() == gone@.len());
    }
    let r = finish_delete(m, table, tabs, new, gone, Ghost(p), Ghost(raised(b0, k)), Ghost(db));
    answer(m, r, ns, back, Ghost(b0), Ghost(cost_one(s, args, db)), Ghost(m0), Ghost(sem_one(s, args, db)), Ghost(db))
}

/// DELETE, bound. The rows that go are given back.
#[verifier::spinoff_prover]
fn back_delete<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: Schema,
    pred: XExpr,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    Ghost(s): Ghost<SStmt>,
    Ghost(args): Ghost<SArgs>,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ({
            let t = db[table@];
            &&& touched(s, args, db) == match collect(SStage { pred: rv(pred), out: Seq::empty(), cap: None }, t.rows) {
                Err(e) => Err::<Seq<SRow>, SqlErr>(e),
                Ok(_) => Ok(hits(rv(pred), t.rows)),
            }
            &&& sem_one(s, args, db) == out_count(settled(deleted(db, table@, rv(pred))))
            &&& cost_one(s, args, db) == after(1, delete_ends(t, table@, rv(pred), db))
            &&& no_more(delete_cost(t, rv(pred)), delete_ends(t, table@, rv(pred), db))
        }),
        st@.pred == always(),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(s, st@, names(ns@), args, db), r),
        paid(b0, final(m).work(), returning_cost(s, args, db), r),
{
    hide(checked);
    hide(deleted);
    hide(sem_one);
    hide(schema_wf);
    hide(delete_cost);
    hide(update_cost);
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(hits);
    let ghost m0 = *m;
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
            lemma_back_costs(b0, b2, s, args, db, delete_cost(db[n], p), delete_ends(db[n], n, p, db), r->Err_0 is Sql);
        }
    }
    let (new, old) = match r {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    proof {
        lemma_read_only(b0, b2, db[n], p, Seq::empty(), new@.len());
    }
    let back = match collect_exec(m, st, old.all()) {
        Err(e) => {
            let ghost b3 = m.work();
            m.give(old.free());
            m.give(new.free());
            proof {
                lemma_none_back(b0, b2, b3, s, args, db, delete_cost(db[n], p), delete_ends(db[n], n, p, db), new@.len());
            }
            return Err(DbErr::Sql(e));
        },
        Ok(x) => x,
    };
    proof {
        lemma_every(st@.out, rows(old@));
        assert(st@ == SStage { pred: always(), out: st@.out, cap: None });
        lemma_raised(b1, b2, m.work(), collect_cost(pick_stage(p, Seq::empty(), db[n].schema.cols.len()), seq![db[n]]), 2 * new@.len(), new@.len());
    }
    delete_back(m, table, tabs, new, old, back, ns, Ghost(p), Ghost(s), Ghost(st@), Ghost(args), Ghost(b0), Ghost(db))
}

/// What an UPDATE or DELETE with a subquery that waits does and costs, with the rows that change.
proof fn lemma_each_touched(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db.dom().contains(n),
        any_waits(args.subs),
    ensures
        ({
            let s = change_stmt(n, sets, wher);
            let t = db[n];
            let c = found_cost(t, n, sets, wher, args, db);
            &&& cost_one(s, args, db) == after(1, each_ends(n, sets, wher, args, db))
            &&& match each_changes(t, n, sets, wher, args, db) {
                Err(e) => touched(s, args, db) == Err::<Seq<SRow>, SqlErr>(e) && each_ends(n, sets, wher, args, db) == c,
                Ok((new, gone)) => {
                    &&& touched(s, args, db) == Ok::<Seq<SRow>, SqlErr>(if sets is Some { new } else { gone })
                    &&& sem_one(s, args, db) == out_count(ended_as(sets is Some, swapped_rows(db, n, gone, if sets is Some { new } else { Seq::empty() })))
                    &&& each_ends(n, sets, wher, args, db) == swap_ends(c, db, n, new, gone, outs(t, n, sets, wher, args, db), sets is Some, looks(t, n, sets, wher, args, db))
                    &&& no_more(read_all(c, gone.len()), each_ends(n, sets, wher, args, db))
                },
            }
        }),
{
    hide(sem_one);
    lemma_touched_each(n, sets, wher, args, db);
    lemma_sem_each(n, sets, wher, args, db);
    lemma_cost_each(n, sets, wher, args, db);
    lemma_each_known(n, sets, wher, args, db);
}

/// UPDATE or DELETE with a subquery that waits: the new rows, or those that go, are given back.
#[verifier::spinoff_prover]
fn back_each<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: Schema,
    sets: Option<&Vec<SetItem>>,
    wher: &Option<PExpr>,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    args: Args,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        any_waits(args@.subs),
        st@.pred == always(),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(change_stmt(table@, osets(sets), oev(*wher)), st@, names(ns@), args@, db), r),
        paid(b0, final(m).work(), returning_cost(change_stmt(table@, osets(sets), oev(*wher)), args@, db), r),
{
    hide(sem_one);
    hide(collect);
    hide(schema_wf);
    let ghost m0 = *m;
    let ghost n = table@;
    let ghost w = oev(*wher);
    let ghost s = change_stmt(n, osets(sets), w);
    let ghost b1 = m.work();
    let ghost c = found_cost(db[n], n, osets(sets), w, args@, db);
    let ghost d = each_ends(n, osets(sets), w, args@, db);
    proof {
        lemma_each_touched(n, osets(sets), w, args@, db);
    }
    let r = changes_exec(m, table, &sc, sets, wher, args, Ghost(db));
    let ghost b2 = m.work();
    let (new, gone, look, still) = match r {
        Ok(x) => x,
        Err(e) => {
            proof {
                assert(no_more(c, d));
                lemma_back_costs(b0, b2, s, args@, db, c, d, e is Sql);
            }
            return Err(e);
        },
    };
    let ghost k = new@.len();
    proof {
        assert(k == gone@.len()) by {
            reveal(swap_ok);
            assert(rows(new@).len() == k);
        }
        assert(rows(gone@).len() == gone@.len());
    }
    let update = sets.is_some();
    let ghost src = if update { rows(new@) } else { rows(gone@) };
    let back = match collect_exec(
        m,
        st,
        if update {
            new.all()
        } else {
            gone.all()
        },
    ) {
        Err(e) => {
            let ghost b3 = m.work();
            m.give(gone.free());
            m.give(new.free());
            proof {
                lemma_none_back(b0, b2, b3, s, args@, db, read_all(c, k), d, k);
            }
            return Err(DbErr::Sql(e));
        },
        Ok(x) => x,
    };
    proof {
        lemma_every(st@.out, src);
        assert(st@ == SStage { pred: always(), out: st@.out, cap: None });
        assert(rows(back@).len() == back@.len());
        lemma_raised(b1, b2, m.work(), c, 2 * k, k);
    }
    let r = swap_exec(m, table, &sc, new, gone, update, look, still, Ghost(outs(db[n], n, osets(sets), w, args@, db)), Ghost(raised(b1, k)), Ghost(c), Ghost(db));
    proof {
        reveal(returning_cost);
    }
    answer(m, r, ns, back, Ghost(b0), Ghost(cost_one(s, args@, db)), Ghost(m0), Ghost(sem_one(s, args@, db)), Ghost(db))
}

/// The schema at least is read.
proof fn lemma_one_read(s: SStmt, args: SArgs, db: SDb)
    requires
        gives_back(s),
    ensures
        cost_one(s, args, db).reads >= 1,
{
    match s {
        SStmt::Insert { table, cols, rows } => lemma_cost_insert(table, cols, rows, args, db),
        SStmt::InsertSelect { table, cols, q } => lemma_cost_insert_select(table, cols, q, args, db),
        SStmt::Upsert { src, on } => lemma_cost_upsert(*src, on, args, db),
        SStmt::Update { table, sets, wher } => if any_waits(args.subs) {
            lemma_cost_each(table, Some(sets), wher, args, db)
        } else {
            lemma_cost_update(table, sets, wher, args, db)
        },
        SStmt::Delete { table, wher } => if any_waits(args.subs) {
            lemma_cost_each(table, None, wher, args, db)
        } else {
            lemma_cost_delete(table, wher, args, db)
        },
        _ => {},
    }
}

fn changed_exec(q: &Stmt) -> (r: Vec<u8>)
    ensures
        r@ == changed_table(q@),
{
    match q {
        Stmt::Update { table, .. } => copy_bytes(table.as_slice()),
        Stmt::Delete { table, .. } => copy_bytes(table.as_slice()),
        Stmt::Upsert { src, .. } => into_exec(src),
        _ => into_exec(q),
    }
}

/// Once RETURNING is bound, with the schema at hand.
#[verifier::spinoff_prover]
fn back_bound<M: OrderedMap>(
    m: &mut Meter<M>,
    q: &Stmt,
    table: &Vec<u8>,
    sc: Schema,
    st: &Stage,
    ns: Vec<Vec<u8>>,
    args: Args,
    Ghost(b0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        gives_back(q@),
        table@ == changed_table(q@),
        st@.pred == always(),
        st@.cap is None,
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        old(m).work() == (Work { reads: b0.reads + 1, ..b0 }),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, once_bound(q@, st@, names(ns@), args@, db), r),
        paid(b0, final(m).work(), returning_cost(q@, args@, db), r),
{
    hide(sem_one);
    hide(bind_update);
    hide(bind_cond);
    hide(collect);
    hide(update_cost);
    hide(delete_cost);
    proof {
        reveal(returning_cost);
    }
    match q {
        Stmt::Update { table: _, sets, wher } => {
            if any_waits_exec(args.subs) {
                return back_each(m, table, sc, Some(sets), wher, st, ns, args, Ghost(b0), Ghost(db));
            }
            proof {
                lemma_update_known(table@, setsv(sets@), oev(*wher), args@, db);
            }
            let (pred, out) = match bind_update_exec(&sc, table, sets, wher, args, Ghost(db[table@])) {
                Err(e) => return Err(DbErr::Sql(e)),
                Ok(x) => x,
            };
            back_update(m, table, sc, pred, out, st, ns, Ghost(q@), Ghost(args@), Ghost(b0), Ghost(db))
        },
        Stmt::Delete { table: _, wher } => {
            if any_waits_exec(args.subs) {
                return back_each(m, table, sc, None, wher, st, ns, args, Ghost(b0), Ghost(db));
            }
            proof {
                lemma_delete_known(table@, oev(*wher), args@, db);
            }
            let mut scope: Vec<ScopeCol> = Vec::new();
            push_scope(&mut scope, table, &sc.cols);
            assert(scopev(scope@) =~= scope_of(table@, sc@.cols));
            let env = Env { scope: &scope, args, group: None, cols: None };
            let pred = match bind_plain(wher, &env) {
                Err(e) => return Err(DbErr::Sql(e)),
                Ok(p) => p,
            };
            back_delete(m, table, sc, pred, st, ns, Ghost(q@), Ghost(args@), Ghost(b0), Ghost(db))
        },
        Stmt::Upsert { src, on } => back_upsert(m, src, on, table, sc, st, ns, args, Ghost(b0), Ghost(db)),
        _ => back_insert(m, q, table, sc, st, ns, args, Ghost(b0), Ghost(db)),
    }
}

/// `sem::returning_sem`
#[verifier::spinoff_prover]
pub fn exec_returning<M: OrderedMap>(m: &mut Meter<M>, q: &Box<Stmt>, items: &Vec<Item>, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, returning_sem(stmtv(**q), itemsv(items@), args@, db), r),
        paid(old(m).work(), final(m).work(), returning_cost(stmtv(**q), args@, db), r),
{
    hide(sem_one);
    hide(collect);
    hide(bind_back);
    let ghost s = stmtv(**q);
    let ghost b0 = m.work();
    proof {
        reveal(returning_sem);
        if gives_back(s) {
            lemma_one_read(s, args@, db);
        }
    }
    match &**q {
        Stmt::Insert { .. } | Stmt::InsertSelect { .. } | Stmt::Upsert { .. } | Stmt::Update { .. } | Stmt::Delete { .. } => {},
        _ => return Err(DbErr::Sql(SqlErr::Syntax)),
    }
    let table = changed_exec(q);
    assert(returning_cost(s, args@, db).reads >= 1) by {
        reveal(returning_cost);
    }
    let sc = match need_schema(m, &table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, &table, &sc.cols);
    assert(scopev(scope@) =~= scope_of(table@, sc@.cols));
    let l = match bind_back_exec(items, &scope, args) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    let st = Stage { pred: RExpr::Lit(Val::Bool(true)), out: l.es, cap: None };
    back_bound(m, q, &table, sc, &st, l.names, args, Ghost(b0), Ghost(db))
}

} // verus!
