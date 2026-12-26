//! What each statement costs: `cost(q, params, db)` bounds the entries read, the calls that write, the comparisons of rows and the
//! rows and keys in memory, in terms of the rows that the plan touches (`reach::wanted`). `exec::execute_on` is proved to keep it.
#[cfg(verus_only)]
use crate::agg::*;
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::change::{hits, kept};
#[cfg(verus_only)]
use crate::meter::*;
#[cfg(verus_only)]
use crate::reach::*;
#[cfg(verus_only)]
use crate::order::*;
#[cfg(verus_only)]
use crate::reorder::*;
#[cfg(verus_only)]
use crate::ways::*;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::*;
#[cfg(verus_only)]
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
#[cfg(verus_only)]
use crate::uniq::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

pub open spec fn tables_of(ns: Seq<Name>, db: SDb) -> Seq<STable> {
    ns.map_values(|n: Name| db[n])
}

/// Runs a stage over the tables `ts`: the cost of reading them (`scan_cost`).
pub open spec fn collect_cost(q: SStage, ts: Seq<STable>) -> Cost {
    scan_cost(q, Ok(Seq::empty()), Seq::empty(), ts)
}

/// The rows a stage gives; 0 on an error.
pub open spec fn given(q: SStage, ts: Seq<STable>) -> nat {
    match collect(q, cross(Seq::empty(), rows_of(ts))) {
        Ok(v) => v.len(),
        Err(_) => 0,
    }
}

/// The rows a stage has in memory at the end. On an error those kept until then are no more than were read.
pub open spec fn kept_of(q: SStage, ts: Seq<STable>) -> nat {
    if collect(q, cross(Seq::empty(), rows_of(ts))) is Ok {
        given(q, ts)
    } else {
        collect_cost(q, ts).reads + 1
    }
}

/// DISTINCT groups the result rows.
pub open spec fn distinct_cost(q: SQuery, n: nat) -> nat {
    if q.distinct {
        group_cost(n, q.out.len() as int)
    } else {
        0
    }
}

pub proof fn lemma_end_cost_up(q: SQuery, a: nat, b: nat)
    requires
        a <= b,
    ensures
        distinct_cost(q, a) + sort_cost(a) <= distinct_cost(q, b) + sort_cost(b),
{
    lemma_sort_cost_up(a, b);
    lemma_group_cost_up(a, b, q.out.len() as int);
}

pub open spec fn fns_of(aggs: Seq<SAgg>) -> Seq<AggFn> {
    aggs.map_values(|a: SAgg| a.f)
}

/// The comparisons after the first pass gave `n` rows.
pub open spec fn end_cmps(q: SQuery, n: nat) -> nat {
    match q.group {
        None => distinct_cost(q, n) + sort_cost(n),
        Some((g, aggs)) => {
            let k = group_most(n, g.len() as int);
            group_cost(n, g.len() as int) + aggs_cost(fns_of(aggs), n) + distinct_cost(q, k) + sort_cost(k)
        },
    }
}

/// The rows in memory then, besides those `n`.
pub open spec fn end_peak(q: SQuery, n: nat) -> nat {
    match q.group {
        None => n,
        Some((g, aggs)) => aggs_held(fns_of(aggs), n) + 2 * group_most(n, g.len() as int),
    }
}

/// One scan of the table of the step for each of the rows `ws`.
pub open spec fn mates_cost(ws: Seq<SRow>, s: SStep, db: SDb) -> Cost
    decreases ws.len(),
{
    if ws.len() == 0 {
        free_of_charge()
    } else {
        then(mates_cost(ws.drop_last(), s, db), scan_cost(step_stage(s), Ok(Seq::empty()), ws.last(), seq![db[s.table]]))
    }
}

/// A step has the rows from before it in memory, and those that it makes.
pub open spec fn partners_cost(ws: Seq<SRow>, s: SStep, db: SDb) -> Cost {
    let c = mates_cost(ws, s, db);
    let made = match join_rows(ws, s, db) {
        Ok(r) => r.len(),
        Err(_) => ws.len() + c.reads,
    };
    Cost { peak: ws.len() + made + c.peak, ..c }
}

/// The scan that gives a table whole.
pub open spec fn whole_stage(t: STable) -> SStage {
    SStage { pred: always(), out: own_cols(t.schema.cols.len()), cap: None }
}

/// What a RIGHT JOIN adds when `k` rows were joined: the table is read once more, each of the `k` rows finds its partner among the `n`
/// rows by halving, and the `n` rows, a mark for each, and those that are added are in memory with the `k`.
pub open spec fn alone_cost(k: nat, t: STable) -> Cost {
    let c = collect_cost(whole_stage(t), seq![t]);
    let n = t.rows.len();
    Cost { cmps: c.cmps + k * (1 + lg(n)), peak: k + 3 * n + c.peak, ..c }
}

pub open spec fn step_cost(ws: Seq<SRow>, s: SStep, db: SDb) -> Cost {
    let c = partners_cost(ws, s, db);
    match join_rows(ws, s, db) {
        Ok(a) => if s.right {
            then(c, alone_cost(a.len(), db[s.table]))
        } else {
            c
        },
        Err(_) => c,
    }
}

pub open spec fn steps_cost(ws: Seq<SRow>, steps: Seq<SStep>, db: SDb) -> Cost
    decreases steps.len(),
{
    if steps.len() == 0 {
        Cost { peak: ws.len(), ..free_of_charge() }
    } else {
        let c = step_cost(ws, steps[0], db);
        match join_step(ws, steps[0], db) {
            Err(_) => c,
            Ok(r) => then(c, steps_cost(r, steps.skip(1), db)),
        }
    }
}

/// A stage over the tables, and the rows it keeps. If it goes over them in another order (`order`), then the rows found are sorted, and the stage
/// goes over them. If that way it fails on a row, it goes over the tables as written, since the first error there is the one to give.
pub open spec fn pass_cost(q: SStage, ts: Seq<STable>) -> Cost {
    match order_of(q, schemas_of(ts)) {
        None => written_cost(q, ts),
        Some(o) => {
            let st = turned_stage(q.pred, schemas_of(ts), o);
            let c = written_cost(st, perm(ts, o));
            match collect(st, cross(Seq::empty(), rows_of(perm(ts, o)))) {
                Ok(rs) => Cost { cmps: c.cmps + sort_cost(rs.len()), peak: c.peak + rs.len(), ..c },
                Err(_) => then(c, written_cost(q, ts)),
            }
        },
    }
}

/// The same with the tables in the order they have.
pub open spec fn written_cost(q: SStage, ts: Seq<STable>) -> Cost {
    let c = collect_cost(q, ts);
    Cost { peak: c.peak + kept_of(q, ts), ..c }
}

/// Everything up to the first pass. With a LEFT, RIGHT or FULL JOIN the source rows are made in memory before.
pub open spec fn first_cost(q: SQuery, db: SDb) -> Cost {
    let ts = tables_of(q.tables, db);
    if q.steps.len() == 0 {
        pass_cost(first_stage(q), ts)
    } else {
        let c = pass_cost(base_stage(q), ts);
        match collect(base_stage(q), product(q, db)) {
            Err(_) => c,
            Ok(ws) => {
                let c = then(c, steps_cost(ws, q.steps, db));
                match source(q, db) {
                    Err(_) => c,
                    Ok(src) => Cost { peak: c.peak + src.len(), ..c },
                }
            },
        }
    }
}

/// The rows that the first pass gives.
pub open spec fn first_count(q: SQuery, db: SDb) -> nat {
    match first_rows(q, db) {
        Ok(v) => v.len(),
        Err(_) => 0,
    }
}

/// A SELECT without LEFT, RIGHT or FULL JOIN reads its tables once (`scan_cost`) and keeps the rows that the condition leaves, up to LIMIT unless
/// it sorts or groups. Grouping sorts those rows and compares neighbours, and so does DISTINCT; ORDER BY sorts what is left. Each
/// sort of `n` rows takes at most `n * lg(n)` comparisons.
pub open spec fn query_cost(q: SQuery, db: SDb) -> Cost {
    let c = first_cost(q, db);
    let n = first_count(q, db);
    Cost { cmps: c.cmps + end_cmps(q, n), peak: c.peak + end_peak(q, n), ..c }
}

/// `n` rows put in or taken out, with their entries in every index; an entry too long for a key is read first (`slots`).
pub open spec fn move_cost(sc: SSchema, n: nat) -> Cost {
    Cost { reads: n * sc.idx.len(), writes: n * (1 + sc.idx.len()), ..free_of_charge() }
}

/// `n` new rows: the key of each is looked up, and its columns in each UNIQUE index, and it is put in; those before a wrong one are
/// taken out again.
pub open spec fn insert_cost(sc: SSchema, n: nat) -> Cost {
    Cost { reads: n + 3 * (n * sc.idx.len()), writes: 2 * (n * (1 + sc.idx.len())), ..free_of_charge() }
}

/// The query of INSERT .. SELECT; one that does not fit is only bound.
#[verifier::opaque]
pub open spec fn source_cost(sc: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Cost {
    match check_source(sc, name, cols, q, args, db) {
        Err(_) => after(comp_reads(q, args.subs), free_of_charge()),
        Ok(_) => comp_cost(q, None, args, db),
    }
}

/// INSERT .. SELECT: the query, and then its rows are put in, which stay in memory until then.
pub open spec fn insert_select_cost(sc: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Cost {
    let c = source_cost(sc, name, cols, q, args, db);
    match plan_select(sc, name, cols, q, args, db) {
        Err(_) => c,
        Ok(new) => Cost { peak: new.len() + c.peak, ..then(c, insert_cost(sc, new.len())) },
    }
}

/// Looking for the rows that meet `k`, which are held while they are counted.
pub open spec fn find_cost(t: STable, k: SRExpr) -> Cost {
    let st = pick_stage(k, Seq::empty(), t.schema.cols.len());
    let c = collect_cost(st, seq![t]);
    Cost { peak: c.peak + 2 * kept_of(st, seq![t]), ..c }
}

pub open spec fn both_conds(k: SRExpr, w: SRExpr) -> SRExpr {
    RExpr::Bin(BinOp::And, Box::new(k), Box::new(w))
}

/// The update of the rows that meet `k` too.
pub open spec fn meet_cost(t: STable, k: SRExpr, b: Res<(SRExpr, Seq<SRExpr>)>) -> Cost {
    match b {
        Err(_) => free_of_charge(),
        Ok((w, out)) => update_cost(t, both_conds(k, w), out),
    }
}

/// How many they are.
pub open spec fn meets(t: STable, k: SRExpr, b: Res<(SRExpr, Seq<SRExpr>)>) -> nat {
    match b {
        Err(_) => 0,
        Ok((w, out)) => given(pick_stage(both_conds(k, w), out, t.schema.cols.len()), seq![t]),
    }
}

/// `sem::up_step`: the searches for a row in the way and the new row; or the row in the way is looked for, and then updated.
pub open spec fn up_step_cost(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Cost {
    let c = Cost { reads: 1 + 2 * t.schema.idx.len(), ..crate::store::row_cost(t.schema) };
    match cs {
        Some(cs) if check_new(t.schema, r) is Ok && taken(t.schema, t.rows, r) => {
            let k = agrees(cs, r);
            then(
                c,
                then(
                    find_cost(t, k),
                    match act {
                        SOnAct::Nothing => free_of_charge(),
                        SOnAct::Update { sets, wher } => meet_cost(t, k, bind_update(t, name, sets, wher, beside(args, t.schema, r))),
                    },
                ),
            )
        },
        _ => c,
    }
}

/// What is kept to undo `sem::up_step`: a note, and for an update the new row and the old.
/// The rows that this row of an upsert replaces.
pub open spec fn step_gone(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Seq<SRow> {
    match (cs, act) {
        (Some(cs), SOnAct::Update { sets, wher }) if check_new(t.schema, r) is Ok && taken(t.schema, t.rows, r) => match bind_update(
            t,
            name,
            sets,
            wher,
            beside(args, t.schema, r),
        ) {
            Err(_) => Seq::empty(),
            Ok((w, _)) => hits(both_conds(agrees(cs, r), w), t.rows),
        },
        _ => Seq::empty(),
    }
}

/// How many rows it puts in: itself, or one for each that it replaces.
pub open spec fn step_put(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> nat {
    if taken(t.schema, t.rows, r) {
        step_gone(t, name, r, act, cs, args).len()
    } else {
        1
    }
}

/// All rows that an upsert replaces.
#[verifier::opaque]
pub open spec fn up_gone(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Seq<SRow>
    decreases new.len(),
{
    if new.len() == 0 {
        Seq::empty()
    } else {
        match up_step(t, name, new[0], act, cs, args) {
            Err(_) => Seq::empty(),
            Ok((rs, _)) => step_gone(t, name, new[0], act, cs, args) + up_gone(
                STable { schema: t.schema, rows: rs },
                name,
                new.skip(1),
                act,
                cs,
                args,
            ),
        }
    }
}

/// How many rows it puts in.
#[verifier::opaque]
pub open spec fn up_put(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> nat
    decreases new.len(),
{
    if new.len() == 0 {
        0
    } else {
        match up_step(t, name, new[0], act, cs, args) {
            Err(_) => 0,
            Ok((rs, _)) => step_put(t, name, new[0], act, cs, args) + up_put(
                STable { schema: t.schema, rows: rs },
                name,
                new.skip(1),
                act,
                cs,
                args,
            ),
        }
    }
}

/// The check at the end of an upsert that put in `put` rows and replaced the rows `gone` of the table `n`; `d` is what came out. A row put in is
/// read again, since a later one may have replaced it.
pub open spec fn look_cost(d: SDb, n: Name, put: nat, gone: Seq<SRow>) -> Cost {
    if d[n].schema.links.len() == 0 && d[n].schema.kids.len() == 0 {
        free_of_charge()
    } else {
        let c = crate::refs::refs_cost(d, n, put, gone);
        Cost { reads: put + c.reads, peak: put + gone.len() + c.peak, ..c }
    }
}

#[verifier::opaque]
pub open spec fn up_ends(db: SDb, n: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Cost {
    match up_all(db[n], n, new, act, cs, args) {
        Err(_) => free_of_charge(),
        Ok((rs, _)) => look_cost(with_rows(db, n, rs), n, up_put(db[n], n, new, act, cs, args), up_gone(db[n], n, new, act, cs, args)),
    }
}

/// What the first held is still held during the second.
pub open spec fn then_up(c: Cost, d: Cost) -> Cost {
    Cost { peak: c.peak + d.peak, ..then(c, d) }
}

pub open spec fn up_kept(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> nat {
    match (cs, act) {
        (Some(cs), SOnAct::Update { sets, wher }) if check_new(t.schema, r) is Ok && taken(t.schema, t.rows, r) => 1 + 2 * meets(
            t,
            agrees(cs, r),
            bind_update(t, name, sets, wher, beside(args, t.schema, r)),
        ),
        _ => 1,
    }
}

/// `sem::up_all`. For each row also what it takes to undo it, should a later one fail.
#[verifier::opaque]
pub open spec fn up_cost(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Cost
    decreases new.len(),
{
    if new.len() == 0 {
        free_of_charge()
    } else {
        let c = up_step_cost(t, name, new[0], act, cs, args);
        match up_step(t, name, new[0], act, cs, args) {
            Err(_) => c,
            Ok((rs, _)) => {
                let h = up_kept(t, name, new[0], act, cs, args);
                let u = move_cost(t.schema, h);
                let d = up_cost(STable { schema: t.schema, rows: rs }, name, new.skip(1), act, cs, args);
                Cost {
                    reads: c.reads + u.reads + d.reads,
                    writes: c.writes + u.writes + d.writes,
                    cmps: c.cmps + d.cmps,
                    peak: h + most(c.peak, d.peak),
                }
            },
        }
    }
}

/// What it costs to know the rows that an INSERT proposes, and those of VALUES are in memory.
#[verifier::opaque]
pub open spec fn proposed_cost(src: SStmt, args: SArgs, db: SDb) -> Cost {
    match src {
        SStmt::Insert { table, cols, rows } => Cost { peak: rows.len(), ..free_of_charge() },
        SStmt::InsertSelect { table, cols, q } => source_cost(db[table].schema, table, cols, q, args, db),
        _ => free_of_charge(),
    }
}

/// INSERT .. ON CONFLICT, once the schema is read.
#[verifier::opaque]
pub open spec fn upsert_cost(src: SStmt, on: SOn, args: SArgs, db: SDb) -> Cost {
    let n = into_table(src);
    match bind_on(db[n], n, on, args) {
        Err(_) => free_of_charge(),
        Ok(cs) => {
            let c = proposed_cost(src, args, db);
            match proposed(src, args, db) {
                Err(_) => c,
                Ok(new) => {
                    let d = then_up(up_cost(db[n], n, new, on.act, cs, args), up_ends(db, n, new, on.act, cs, args));
                    Cost { peak: c.peak + new.len() + d.peak, ..then(c, d) }
                },
            }
        },
    }
}

/// What UPDATE and DELETE read a table with: the new row, if any, and the old.
pub open spec fn pick_stage(pred: SRExpr, out: Seq<SRExpr>, n: nat) -> SStage {
    SStage { pred, out: out + Seq::new(n, |i: int| RExpr::Col(i as usize)), cap: None }
}

/// An UPDATE has the old and the new rows in memory, and then replaces them.
pub open spec fn update_cost(t: STable, pred: SRExpr, out: Seq<SRExpr>) -> Cost {
    let st = pick_stage(pred, out, t.schema.cols.len());
    let c = collect_cost(st, seq![t]);
    let d = put_cost(t.schema, out, given(st, seq![t]));
    Cost { reads: c.reads + d.reads, writes: d.writes, peak: c.peak + 2 * kept_of(st, seq![t]), ..c }
}

pub open spec fn delete_cost(t: STable, pred: SRExpr) -> Cost {
    let st = pick_stage(pred, Seq::empty(), t.schema.cols.len());
    let c = collect_cost(st, seq![t]);
    let (n, k) = (given(st, seq![t]), t.schema.idx.len());
    Cost { reads: c.reads + n * k, writes: n * (1 + k), peak: c.peak + 2 * kept_of(st, seq![t]), ..c }
}

/// CREATE UNIQUE INDEX first reads the rows and sorts their columns, then does what CREATE INDEX does.
pub open spec fn new_index_cost(t: STable, uniq: bool) -> Cost {
    if uniq {
        then(uniq_cost(t.rows.len()), index_cost(t))
    } else {
        index_cost(t)
    }
}

/// CREATE INDEX and DROP INDEX read the table once and have its entries in memory.
pub open spec fn index_cost(t: STable) -> Cost {
    Cost { reads: 2 * t.rows.len() + 1, writes: t.rows.len() + 1, cmps: 0, peak: t.rows.len() }
}

/// ALTER TABLE has the rows in memory and writes each again.
pub open spec fn alter_cost(t: STable) -> Cost {
    Cost { reads: t.rows.len() + 1, writes: t.rows.len() + 1, cmps: 0, peak: t.rows.len() }
}

/// The parents of `n` foreign keys learn of them, or forget them.
pub open spec fn relate_cost(n: nat) -> Cost {
    Cost { reads: n, writes: n, cmps: 0, peak: 0 }
}

/// CREATE TABLE with `n` foreign keys, whose parents' schemas are read first.
pub open spec fn create_cost(n: nat) -> Cost {
    then(Cost { reads: 1 + n, writes: 1, cmps: 0, peak: 0 }, relate_cost(n))
}

pub open spec fn drop_cost(t: STable) -> Cost {
    let (n, k) = (t.rows.len(), t.schema.idx.len());
    Cost { reads: n * (1 + k) + 1, writes: n * (1 + k) + 1, cmps: 0, peak: 1 }
}

/// The tables of a FROM, whose schemas are read.
pub open spec fn from_len(q: SSelect) -> nat {
    if q.from is None {
        0
    } else {
        1 + q.joins.len()
    }
}

/// After reading `n` schemas.
pub open spec fn after(n: nat, c: Cost) -> Cost {
    Cost { reads: n + c.reads, ..c }
}

pub open spec fn on_table(db: SDb, n: Name, c: spec_fn(STable) -> Cost) -> Cost {
    after(1, if db.dom().contains(n) { c(db[n]) } else { free_of_charge() })
}

/// A table written anew: its rows are read, then taken out with their index entries one by one, and put in again.
pub open spec fn rebuild_cost(t: STable) -> Cost {
    let n = t.rows.len();
    let e = n * (1 + t.schema.idx.len());
    Cost { reads: n + 2 * e + 2, writes: 2 * e + 2, cmps: 0, peak: n + 1 }
}

pub open spec fn reshape_cost(t: STable, act: SAlter) -> Cost {
    match act {
        SAlter::RenameTable(_) => after(1, rebuild_cost(t)),
        SAlter::RenameColumn { .. } => Cost { writes: 1, ..free_of_charge() },
        SAlter::DropColumn { .. } => rebuild_cost(t),
    }
}

/// A statement that costs `c`, gives `r` and then has to know that every row has its parents (`refs::settle`): `new` rows were put into `n`
/// and `gone` taken out, of which the keys of `look` may be missing, and `held` rows are in memory meanwhile.
#[verifier::opaque]
pub open spec fn ended(c: Cost, r: Res<(SDb, nat)>, n: Name, held: nat, new: nat, look: Seq<SRow>, gone: nat) -> Cost {
    match r {
        Err(_) => c,
        Ok((d, _)) => {
            let e = crate::refs::settle_cost(d, n, new, look, gone);
            then(c, Cost { peak: held + e.peak, ..e })
        },
    }
}

/// The same of a DELETE (`sweep::settle_gone`), which took the rows `gone` out of `n`.
#[verifier::opaque]
pub open spec fn ended_gone(c: Cost, r: Res<(SDb, nat)>, n: Name, held: nat, gone: Seq<SRow>) -> Cost {
    match r {
        Err(_) => c,
        Ok((d, _)) => {
            let e = crate::toll::leave_cost(d, n, gone);
            then(c, Cost { peak: held + e.peak, ..e })
        },
    }
}

/// The new rows have the keys that the old ones had.
pub open spec fn keeps_key(sc: SSchema, out: Seq<SRExpr>) -> bool {
    forall|k: int| 0 <= k < sc.pk.len() ==> out[#[trigger] sc.pk[k] as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(sc.pk[k])
}

/// An UPDATE that makes `out` of a row leaves these columns alone.
pub open spec fn stays(cols: Seq<usize>, out: Seq<SRExpr>) -> bool {
    forall|k: int| 0 <= k < cols.len() ==> out[#[trigger] cols[k] as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(cols[k])
}

/// How many of the indexes have a column that changes.
pub open spec fn shifted(idx: Seq<SIndex>, out: Seq<SRExpr>) -> nat
    decreases idx.len(),
{
    if idx.len() == 0 {
        0
    } else {
        shifted(idx.drop_last(), out) + if stays(idx.last().cols, out) {
            0nat
        } else {
            1
        }
    }
}

/// The primary key and the columns of the UNIQUE indexes stay, so no new row can clash, and each is written where it is.
pub open spec fn quiet(sc: SSchema, out: Seq<SRExpr>) -> bool {
    stays(sc.pk, out) && forall|k: int| 0 <= k < sc.idx.len() ==> (#[trigger] sc.idx[k]).uniq ==> stays(sc.idx[k].cols, out)
}

/// `n` rows written where they are: each once, and out of and into each index with a changed column.
pub open spec fn in_place_cost(sc: SSchema, out: Seq<SRExpr>, n: nat) -> Cost {
    let k = shifted(sc.idx, out);
    Cost { reads: 2 * (n * k), writes: n + 2 * (n * k), ..free_of_charge() }
}

/// `n` rows replaced by what `out` makes of them. Unless all can be written where they are, the old ones go and the new ones are put in; on a
/// wrong one the same is done backwards.
pub open spec fn put_cost(sc: SSchema, out: Seq<SRExpr>, n: nat) -> Cost {
    if quiet(sc, out) {
        in_place_cost(sc, out, n)
    } else {
        let k = sc.idx.len();
        Cost { reads: n + 5 * (n * k), writes: 4 * (n * (1 + k)), ..free_of_charge() }
    }
}

/// The rows that an UPDATE takes out, unless their keys stay.
pub open spec fn may_miss(t: STable, pred: SRExpr, out: Seq<SRExpr>) -> Seq<SRow> {
    if keeps_key(t.schema, out) {
        Seq::empty()
    } else {
        hits(pred, t.rows)
    }
}

#[verifier::opaque]
pub open spec fn insert_ends(t: STable, table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs, db: SDb) -> Cost {
    let n = rows.len();
    ended(Cost { peak: n, ..insert_cost(t.schema, n) }, insert_sem(table, cols, rows, args, db), table, n, n, Seq::empty(), 0)
}

#[verifier::opaque]
pub open spec fn insert_select_ends(t: STable, table: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Cost {
    let n = match plan_select(t.schema, table, cols, q, args, db) {
        Err(_) => 0,
        Ok(new) => new.len(),
    };
    ended(insert_select_cost(t.schema, table, cols, q, args, db), insert_select_sem(table, cols, q, args, db), table, n, n, Seq::empty(), 0)
}

/// UPDATE, once it is bound.
#[verifier::opaque]
pub open spec fn update_ends(t: STable, table: Name, pred: SRExpr, out: Seq<SRExpr>, db: SDb) -> Cost {
    let n = hits(pred, t.rows).len();
    ended(update_cost(t, pred, out), updated(db, table, pred, out), table, 2 * n, n, may_miss(t, pred, out), n)
}

/// DELETE, once it is bound.
#[verifier::opaque]
pub open spec fn delete_ends(t: STable, table: Name, pred: SRExpr, db: SDb) -> Cost {
    let n = hits(pred, t.rows).len();
    ended_gone(delete_cost(t, pred), deleted(db, table, pred), table, 2 * n, hits(pred, t.rows))
}

/// `sem::update_sem`, once it is bound.
pub open spec fn updated(db: SDb, n: Name, pred: SRExpr, out: Seq<SRExpr>) -> Res<(SDb, nat)> {
    match collect(SStage { pred, out, cap: None }, db[n].rows) {
        Err(e) => Err(e),
        Ok(new) => match insert_all(db[n].schema, kept(pred, db[n].rows), new) {
            Err(e) => Err(e),
            Ok(rows) => Ok((with_rows(db, n, rows), new.len())),
        },
    }
}

/// `sem::delete_sem`, once it is bound.
pub open spec fn deleted(db: SDb, n: Name, pred: SRExpr) -> Res<(SDb, nat)> {
    match collect(SStage { pred, out: Seq::empty(), cap: None }, db[n].rows) {
        Err(e) => Err(e),
        Ok(new) => Ok((with_rows(db, n, kept(pred, db[n].rows)), new.len())),
    }
}

/// The cost of a statement without subqueries, or once they have been run.
/// (Opaque, as `sem::sem_one` is not: `lemma_cost_*` say it one kind at a time.)
#[verifier::opaque]
pub open spec fn cost_one(s: SStmt, args: SArgs, db: SDb) -> Cost {
    match s {
        SStmt::Create { name, cols, cons } => create_cost((col_fks(cols) + tab_fks(cons)).len()),
        SStmt::Drop { name } => on_table(db, name, |t: STable| then(relate_cost(t.schema.links.len()), drop_cost(t))),
        SStmt::CreateIndex { name, table, cols, uniq } => on_table(db, table, |t: STable| new_index_cost(t, uniq)),
        SStmt::DropIndex { name, table } => on_table(db, table, |t: STable| index_cost(t)),
        SStmt::AddColumn { table, word, col } => on_table(db, table, |t: STable| alter_cost(t)),
        SStmt::Alter { table, act } => on_table(db, table, |t: STable| reshape_cost(t, act)),
        SStmt::Insert { table, cols, rows } => on_table(
            db,
            table,
            |t: STable| insert_ends(t, table, cols, rows, args, db),
        ),
        SStmt::InsertSelect { table, cols, q } => on_table(db, table, |t: STable| insert_select_ends(t, table, cols, q, args, db)),
        SStmt::Upsert { src, on } => on_table(db, into_table(*src), |t: STable| upsert_cost(*src, on, args, db)),
        SStmt::Select(q) => comp_cost(q, None, args, db),
        SStmt::Update { table, sets, wher } => on_table(
            db,
            table,
            |t: STable|
                if any_waits(args.subs) {
                    each_ends(table, Some(sets), wher, args, db)
                } else {
                    match bind_update(t, table, sets, wher, args) {
                        Ok((pred, out)) => update_ends(t, table, pred, out, db),
                        Err(_) => free_of_charge(),
                    }
                },
        ),
        SStmt::Delete { table, wher } => on_table(
            db,
            table,
            |t: STable|
                if any_waits(args.subs) {
                    each_ends(table, None, wher, args, db)
                } else {
                    match bind_cond(wher, Cx { scope: scope_of(table, t.schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
                        Ok(w) => delete_ends(t, table, w.e, db),
                        Err(_) => free_of_charge(),
                    }
                },
        ),
        SStmt::Begin | SStmt::Commit | SStmt::Rollback | SStmt::With { .. } | SStmt::IfNeeded { .. } | SStmt::Returning { .. } => free_of_charge(),
    }
}

/// RETURNING: the statement, and what is given back is in memory all the while.
#[verifier::opaque]
pub open spec fn returning_cost(s: SStmt, args: SArgs, db: SDb) -> Cost {
    let c = cost_one(s, args, db);
    let k = match touched(s, args, db) {
        Err(_) => 0,
        Ok(rs) => rs.len(),
    };
    Cost { peak: k + c.peak, ..c }
}

/// `sem::sem_main`
pub open spec fn cost_main(s: SStmt, args: SArgs, db: SDb) -> Cost {
    match s {
        SStmt::Returning { stmt: main, items } => returning_cost(*main, args, db),
        _ => cost_one(s, args, db),
    }
}

/// Its subqueries, and then the rest, while their values are held.
#[verifier::opaque]
pub open spec fn cost_with(subs: Seq<SSubQ>, main: SStmt, params: Seq<SVal>, db: SDb) -> Cost {
    let c = knowns_cost(subs, params, db);
    match known_subs(subs, params, db) {
        Err(_) => c,
        Ok(v) => {
            let d = cost_main(main, top_args(params, v), db);
            then(c, Cost { peak: vals_held(v) + d.peak, ..d })
        },
    }
}

/// The cost of a statement with the parameters `params` on the database `db`: its subqueries, and then the rest, while their
/// values are held.
pub open spec fn cost(s: SStmt, params: Seq<SVal>, db: SDb) -> Cost {
    match s {
        SStmt::With { subs, main } => cost_with(subs, *main, params, db),
        SStmt::IfNeeded { stmt: main } => cost_one(*main, no_subs(params), db),
        _ => cost_main(s, no_subs(params), db),
    }
}

// `cost`, one statement at a time, for proofs that need only the case at hand.

pub proof fn lemma_cost_ddl(name: Name, table: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, ics: Seq<Name>, uniq: bool, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Create { name, cols, cons }, args, db) == create_cost((col_fks(cols) + tab_fks(cons)).len()),
        cost_one(SStmt::Drop { name }, args, db) == after(1, if db.dom().contains(name) { then(relate_cost(db[name].schema.links.len()), drop_cost(db[name])) } else { free_of_charge() }),
        cost_one(SStmt::CreateIndex { name, table, cols: ics, uniq }, args, db) == after(
            1,
            if db.dom().contains(table) { new_index_cost(db[table], uniq) } else { free_of_charge() },
        ),
        cost_one(SStmt::DropIndex { name, table }, args, db) == after(
            1,
            if db.dom().contains(table) { index_cost(db[table]) } else { free_of_charge() },
        ),
{
    reveal(cost_one);
}

pub proof fn lemma_cost_alter(table: Name, word: bool, col: SColDef, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::AddColumn { table, word, col }, args, db) == after(
            1,
            if db.dom().contains(table) { alter_cost(db[table]) } else { free_of_charge() },
        ),
{
    reveal(cost_one);
}

pub proof fn lemma_cost_reshape(table: Name, act: SAlter, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Alter { table, act }, args, db) == after(
            1,
            if db.dom().contains(table) { reshape_cost(db[table], act) } else { free_of_charge() },
        ),
{
    reveal(cost_one);
}

pub proof fn lemma_cost_insert(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Insert { table, cols, rows }, args, db) == after(
            1,
            if db.dom().contains(table) { insert_ends(db[table], table, cols, rows, args, db) } else { free_of_charge() },
        ),
{
    reveal(cost_one);
}

pub proof fn lemma_cost_insert_select(table: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::InsertSelect { table, cols, q }, args, db) == after(
            1,
            if db.dom().contains(table) { insert_select_ends(db[table], table, cols, q, args, db) } else { free_of_charge() },
        ),
{
    hide(comp_cost);
    reveal(cost_one);
}

pub proof fn lemma_cost_upsert(src: SStmt, on: SOn, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Upsert { src: Box::new(src), on }, args, db) == after(
            1,
            if db.dom().contains(into_table(src)) { upsert_cost(src, on, args, db) } else { free_of_charge() },
        ),
{
    hide(comp_cost);
    reveal(cost_one);
}

pub proof fn lemma_cost_select(q: SComp, args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Select(q), args, db) == comp_cost(q, None, args, db),
{
    hide(comp_cost);
    reveal(cost_one);
}

pub proof fn lemma_cost_update(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        cost_one(SStmt::Update { table, sets, wher }, args, db) == after(
            1,
            if db.dom().contains(table) {
                match bind_update(db[table], table, sets, wher, args) {
                    Ok((pred, out)) => update_ends(db[table], table, pred, out, db),
                    Err(_) => free_of_charge(),
                }
            } else {
                free_of_charge()
            },
        ),
{
    hide(bind_update);
    reveal(cost_one);
}

pub proof fn lemma_cost_each(table: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        any_waits(args.subs),
    ensures
        cost_one(crate::cases::change_stmt(table, sets, wher), args, db) == after(
            1,
            if db.dom().contains(table) {
                each_ends(table, sets, wher, args, db)
            } else {
                free_of_charge()
            },
        ),
{
    hide(bind_update);
    hide(bind_cond);
    reveal(cost_one);
}

pub proof fn lemma_cost_delete(table: Name, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        !any_waits(args.subs),
    ensures
        cost_one(SStmt::Delete { table, wher }, args, db) == after(
            1,
            if db.dom().contains(table) {
                match bind_cond(wher, Cx { scope: scope_of(table, db[table].schema.cols), args, group: None, cols: Seq::empty() }, Seq::empty()) {
                    Ok(w) => delete_ends(db[table], table, w.e, db),
                    Err(_) => free_of_charge(),
                }
            } else {
                free_of_charge()
            },
        ),
{
    hide(bind_cond);
    reveal(cost_one);
}

pub proof fn lemma_cost_txn(args: SArgs, db: SDb)
    ensures
        cost_one(SStmt::Begin, args, db) == free_of_charge(),
        cost_one(SStmt::Commit, args, db) == free_of_charge(),
        cost_one(SStmt::Rollback, args, db) == free_of_charge(),
{
    reveal(cost_one);
}

/// What an UPDATE has spent when it read its schema (`b1`), picked its rows (`b2`), and replaced them (`b3`).
pub proof fn lemma_update_bill(b0: Work, b1: Work, b2: Work, b3: Work, t: STable, pred: SRExpr, out: Seq<SRExpr>, n: nat, ok: bool)
    requires
        b1 == (Work { reads: b0.reads + 1, ..b0 }),
        ({
            let st = pick_stage(pred, out, t.schema.cols.len());
            n == given(st, seq![t]) && spent(b1, b2, collect_cost(st, seq![t]), 2 * n, true) && kept_of(st, seq![t]) == n
        }),
        spent(b2, b3, put_cost(t.schema, out, n), 0, ok),
    ensures
        ok ==> b3.held >= 2 * n && spent(b0, Work { held: (b3.held - 2 * n) as nat, ..b3 }, after(1, update_cost(t, pred, out)), 0, true),
        spent(b0, b3, after(1, update_cost(t, pred, out)), 0, false),
{
    hide(given);
    hide(kept_of);
    hide(scan_cost);
    hide(quiet);
    let st = pick_stage(pred, out, t.schema.cols.len());
    assert(collect_cost(st, seq![t]).writes == 0) by {
        lemma_scan_most(st, Ok(Seq::empty()), Seq::empty(), seq![t]);
    }
}

pub proof fn lemma_delete_bill(b0: Work, b1: Work, b2: Work, b3: Work, t: STable, pred: SRExpr, n: nat, ok: bool)
    requires
        b1 == (Work { reads: b0.reads + 1, ..b0 }),
        ({
            let st = pick_stage(pred, Seq::empty(), t.schema.cols.len());
            n == given(st, seq![t]) && spent(b1, b2, collect_cost(st, seq![t]), 2 * n, true) && kept_of(st, seq![t]) == n
        }),
        spent(b2, b3, move_cost(t.schema, n), 0, ok),
    ensures
        ok ==> b3.held >= 2 * n && spent(b0, Work { held: (b3.held - 2 * n) as nat, ..b3 }, after(1, delete_cost(t, pred)), 0, true),
        spent(b0, b3, after(1, delete_cost(t, pred)), 0, false),
{
    hide(given);
    hide(kept_of);
    hide(scan_cost);
    let st = pick_stage(pred, Seq::empty(), t.schema.cols.len());
    assert(collect_cost(st, seq![t]).writes == 0) by {
        lemma_scan_most(st, Ok(Seq::empty()), Seq::empty(), seq![t]);
    }
}

/// `ended`, when the statement gave the database `d` and then its end was settled, with `held` rows in memory all the while.
pub proof fn lemma_ended(b0: Work, b1: Work, b2: Work, c: Cost, e: Cost, held: nat, ok: bool)
    requires
        b1.held >= held,
        spent(b0, Work { held: (b1.held - held) as nat, ..b1 }, after(1, c), 0, true),
        spent(b1, b2, e, 0, ok),
    ensures
        ok ==> b2.held >= held && spent(b0, Work { held: (b2.held - held) as nat, ..b2 }, after(1, then(c, Cost { peak: held + e.peak, ..e })), 0, true),
        spent(b0, b2, after(1, then(c, Cost { peak: held + e.peak, ..e })), 0, false),
{
}

/// The same when the condition or a new value fails on some row, or the store does.
pub proof fn lemma_pick_fails(b0: Work, b1: Work, b2: Work, t: STable, pred: SRExpr, out: Seq<SRExpr>, ok: bool)
    requires
        b1 == (Work { reads: b0.reads + 1, ..b0 }),
        ({
            let st = pick_stage(pred, out, t.schema.cols.len());
            let c = collect_cost(st, seq![t]);
            spent(b1, b2, Cost { peak: c.peak + kept_of(st, seq![t]), ..c }, 0, ok)
        }),
    ensures
        spent(b0, b2, after(1, update_cost(t, pred, out)), 0, ok),
        out.len() == 0 ==> spent(b0, b2, after(1, delete_cost(t, pred)), 0, ok),
{
    hide(given);
    hide(kept_of);
    hide(scan_cost);
    let st = pick_stage(pred, out, t.schema.cols.len());
    assert(collect_cost(st, seq![t]).writes == 0) by {
        lemma_scan_most(st, Ok(Seq::empty()), Seq::empty(), seq![t]);
    }
    let e = 1 + t.schema.idx.len();
    assert(given(st, seq![t]) * e >= 0) by (nonlinear_arith);
    assert(given(st, seq![t]) * t.schema.idx.len() >= 0) by (nonlinear_arith);
    assert(out.len() == 0 ==> out =~= Seq::empty());
}

/// `query_cost` after the schemas are read.
pub proof fn lemma_after(b0: Work, b1: Work, b2: Work, n: nat, c: Cost, kept: nat, ok: bool)
    requires
        spent(b0, b1, Cost { reads: n, ..free_of_charge() }, 0, true),
        spent(b1, b2, c, kept, ok),
    ensures
        spent(b0, b2, after(n, c), kept, ok),
{
}

proof fn lemma_pass_most(q: SStage, ts: Seq<STable>)
    ensures
        pass_cost(q, ts).writes == 0,
        pass_cost(q, ts).reads <= nested(most_ways(q.pred), ts) + match order_of(q, schemas_of(ts)) {
            None => 0,
            Some(o) => nested(most_ways(q.pred), perm(ts, o)),
        },
{
    lemma_scan_most(q, Ok(Seq::empty()), Seq::empty(), ts);
    if let Some(o) = order_of(q, schemas_of(ts)) {
        let st = turned_stage(q.pred, schemas_of(ts), o);
        lemma_scan_most(st, Ok(Seq::empty()), Seq::empty(), perm(ts, o));
        lemma_renum_ways(q.pred, places(schemas_of(ts), o));
    }
}

/// A SELECT costs at most this whatever the plan is: nested loops over whole tables, once for each path that its condition gives, and one
/// sort of what they give.
pub proof fn lemma_query_most(q: SQuery, db: SDb)
    ensures
        q.steps.len() == 0 ==> query_cost(q, db).reads <= ({
            let k = most_ways(first_stage(q).pred);
            let ts = tables_of(q.tables, db);
            nested(k, ts) + match order_of(first_stage(q), schemas_of(ts)) {
                None => 0,
                Some(o) => nested(k, perm(ts, o)),
            }
        }),
        query_cost(q, db).writes == 0,
{
    let ts = tables_of(q.tables, db);
    lemma_pass_most(first_stage(q), ts);
    lemma_pass_most(base_stage(q), ts);
    if let Ok(ws) = collect(base_stage(q), product(q, db)) {
        lemma_steps_write_nothing(ws, q.steps, db);
    }
}

/// And a step at most this: its table read whole for each row before it.
pub proof fn lemma_mates_most(ws: Seq<SRow>, s: SStep, db: SDb)
    ensures
        ({
            let (k, n) = (most_ways(step_stage(s).pred), db[s.table].rows.len());
            &&& mates_cost(ws, s, db).reads <= ws.len() * (k * n + k + n)
            &&& mates_cost(ws, s, db).peak <= k * n + 2
        }),
        mates_cost(ws, s, db).writes == 0,
    decreases ws.len(),
{
    let k = most_ways(step_stage(s).pred);
    let n = k * db[s.table].rows.len() + k + db[s.table].rows.len();
    if ws.len() > 0 {
        let ts = seq![db[s.table]];
        lemma_mates_most(ws.drop_last(), s, db);
        lemma_scan_most(step_stage(s), Ok(Seq::empty()), ws.last(), ts);
        assert(ts.skip(1).len() == 0);
        assert(nested(k, ts) == n) by {
            assert(nested(k, ts.skip(1)) == 0);
            assert(ts[0].rows.len() * 0 == 0);
        }
        assert(table_sizes(k, ts.skip(1)) == 0);
        assert(ws.len() * n == (ws.len() - 1) * n + n) by (nonlinear_arith);
    }
}

proof fn lemma_steps_write_nothing(ws: Seq<SRow>, steps: Seq<SStep>, db: SDb)
    ensures
        steps_cost(ws, steps, db).writes == 0,
    decreases steps.len(),
{
    if steps.len() > 0 {
        lemma_mates_most(ws, steps[0], db);
        lemma_scan_most(whole_stage(db[steps[0].table]), Ok(Seq::empty()), Seq::empty(), seq![db[steps[0].table]]);
        if let Ok(r) = join_step(ws, steps[0], db) {
            lemma_steps_write_nothing(r, steps.skip(1), db);
        }
    }
}

} // verus!
