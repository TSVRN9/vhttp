//! What a subquery means, and what it costs. One that can be bound without the query around it is run once, before that. Another is
//! run for each row of that query, after those conjuncts of WHERE that need no such subquery, and its value stands behind the row in
//! a hidden column.
#[cfg(verus_only)]
use crate::agg::*;
#[cfg(verus_only)]
use crate::ast::*;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::meter::*;
#[cfg(verus_only)]
use crate::sem::*;
#[cfg(verus_only)]
use crate::sort::*;
#[cfg(verus_only)]
use crate::val::*;
use vstd::prelude::*;

verus! {

/// How many rows of a subquery count: EXISTS asks for one, and a value for a second only to refuse it.
pub open spec fn use_cap(u: Use) -> Option<nat> {
    match u {
        Use::Exists => Some(1),
        Use::Value => Some(2),
        Use::List => None,
    }
}

pub open spec fn fewer(a: Option<nat>, b: Option<nat>) -> Option<nat> {
    match (a, b) {
        (Some(x), Some(y)) => if x <= y {
            a
        } else {
            b
        },
        (None, _) => b,
        _ => a,
    }
}

/// The query, ended after the rows that count.
pub open spec fn limited(q: SQuery, u: Use) -> SQuery {
    SQuery { win: SWindow { take: fewer(q.win.take, use_cap(u)), ..q.win }, ..q }
}

/// The first value of each row, in order.
pub open spec fn first_vals(rs: Seq<SRow>) -> Seq<SVal> {
    column(sort(first_cells(rs), seq![false]), 0)
}

pub open spec fn first_cells(rs: Seq<SRow>) -> Seq<SRow> {
    rs.map_values(|r: SRow| if r.len() > 0 { seq![r[0]] } else { seq![Val::Null] })
}

pub open spec fn first_ty(tys: Seq<OTy>) -> OTy {
    if tys.len() > 0 {
        tys[0]
    } else {
        None
    }
}

/// Whether one of them is run for each row.
pub open spec fn any_waits(subs: Seq<SSub>) -> bool {
    exists|i: int| 0 <= i < subs.len() && #[trigger] subs[i] is Each
}

pub open spec fn level(scope: Scope, row: SRow) -> SLevel {
    SLevel { scope, row }
}

/// The query bound, and what its columns are called.
pub open spec fn bind_sel(q: SSelect, args: SArgs, db: SDb) -> Res<(Scope, SQuery)>
    decreases args.subs, 1nat,
{
    match bind_from(q, args, db) {
        Err(e) => Err(e),
        Ok(f) => match hidden_cols(args.subs, args.params, args.outer.push(level(f.scope, nulls(f.scope.len()))), f.scope.len(), db) {
            Err(e) => Err(e),
            Ok(cols) => match bind_select(q, args, cols, db) {
                Err(e) => Err(e),
                Ok(b) => Ok((f.scope, b)),
            },
        },
    }
}

/// The SELECTs of a query, each with whether the UNION before it is a UNION ALL.
pub open spec fn parts(c: SComp) -> Seq<SArm> {
    Seq::new(
        c.arms.len() + 1,
        |i: int|
            SArm {
                q: if i < c.arms.len() {
                    c.arms[i].q
                } else {
                    c.q
                },
                all: i <= 0 || c.arms[i - 1].all,
            },
    )
}

/// The types and the names of the columns of a UNION.
pub open spec fn bind_parts(ps: Seq<SArm>, args: SArgs, db: SDb) -> Res<(Seq<OTy>, Seq<Name>)>
    decreases args.subs, 2 + ps.len(),
{
    if ps.len() <= 1 {
        if ps.len() == 0 {
            Err(SqlErr::Syntax)
        } else {
            match bind_sel(ps[0].q, args, db) {
                Err(e) => Err(e),
                Ok((_, b)) => Ok((b.tys, b.names)),
            }
        }
    } else {
        match bind_parts(ps.drop_last(), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => match bind_sel(ps.last().q, args, db) {
                Err(e) => Err(e),
                Ok((_, b)) => if b.tys.len() != tys.len() {
                    Err(SqlErr::WrongCount)
                } else if !same_tys(tys, b.tys) {
                    Err(SqlErr::WrongType)
                } else {
                    Ok((Seq::new(tys.len(), |i: int| both_ty(tys[i], b.tys[i])), names))
                },
            },
        }
    }
}

/// One SELECT or a UNION, bound. For a UNION this is what is done with the rows of its SELECTs.
pub open spec fn bind_comp(c: SComp, args: SArgs, db: SDb) -> Res<SQuery>
    decreases args.subs, 4 + c.arms.len(),
{
    if c.arms.len() == 0 {
        match bind_sel(c.q, args, db) {
            Err(e) => Err(e),
            Ok((_, b)) => Ok(b),
        }
    } else {
        match bind_parts(parts(c), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => bind_ending(c.order, c.limit, tys, names, args),
        }
    }
}

/// The hidden columns of a query with `n` columns: the `i`-th subquery has the `n + i`-th. To know the type they are bound with NULL
/// for every value of the row, so whether a query is refused does not depend on what is in the tables.
pub open spec fn hidden_cols(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, n: nat, db: SDb) -> Res<Seq<Hidden>>
    decreases subs, 0nat,
{
    if subs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match hidden_cols(subs.drop_last(), params, outer, n, db) {
            Err(e) => Err(e),
            Ok(v) => match hidden_col(subs.last(), params, outer, (n + v.len()) as usize, db) {
                Err(e) => Err(e),
                Ok(h) => Ok(v.push(h)),
            },
        }
    }
}

pub open spec fn hidden_col(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, at: usize, db: SDb) -> Res<Hidden>
    decreases s, 0nat,
{
    match s {
        SSub::Known { .. } => Ok(None),
        SSub::Each { of, q, subs } => if of is List {
            Ok(None)
        } else {
            match bind_comp(q, SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok(b) => if of is Exists {
                    Ok(Some((at, Some(Ty::Bool))))
                } else if b.tys.len() != 1 {
                    Err(SqlErr::WrongCount)
                } else {
                    Ok(Some((at, b.tys[0])))
                },
            }
        },
    }
}

/// The rows of FROM for which subqueries are run: WHERE as far as the `n` columns of FROM can say.
pub open spec fn before(q: SQuery, n: nat) -> SQuery {
    SQuery {
        pred: early(q.pred, n as usize),
        group: None,
        having: always(),
        out: own_cols(n),
        desc: Seq::empty(),
        tys: Seq::empty(),
        names: Seq::empty(),
        distinct: false,
        win: SWindow { skip: 0, take: None },
        ..q
    }
}

pub open spec fn used_as(q: SQuery, u: Option<Use>) -> SQuery {
    match u {
        Some(u) => limited(q, u),
        None => q,
    }
}

/// The query `q` with the arguments `args`: how it was bound, and its rows. As a subquery with the use `u` it ends after the rows
/// that count.
pub open spec fn select_rows(q: SSelect, u: Option<Use>, args: SArgs, db: SDb) -> Res<(SQuery, Seq<SRow>)>
    decreases args.subs, 3nat, 0nat,
{
    match bind_sel(q, args, db) {
        Err(e) => Err(e),
        Ok((sc, b)) => {
            let b = used_as(b, u);
            match if any_waits(args.subs) {
                each_rows(b, sc, args, db)
            } else {
                run_query(b, db)
            } {
                Err(e) => Err(e),
                Ok(rs) => Ok((b, rs)),
            }
        },
    }
}

/// The rows of the SELECTs of a UNION, from the left.
pub open spec fn united(ps: Seq<SArm>, args: SArgs, db: SDb) -> Acc
    decreases args.subs, 4nat, ps.len(),
{
    if ps.len() == 0 {
        Ok(Seq::empty())
    } else {
        match united(ps.drop_last(), args, db) {
            Err(e) => Err(e),
            Ok(a) => match select_rows(ps.last().q, None, args, db) {
                Err(e) => Err(e),
                Ok((b, rs)) => union_with(a, rs, ps.last().all, b.tys.len()),
            },
        }
    }
}

/// `select_rows` for one SELECT or a UNION.
pub open spec fn comp_rows(c: SComp, u: Option<Use>, args: SArgs, db: SDb) -> Res<(SQuery, Seq<SRow>)>
    decreases args.subs, 5nat, 0nat,
{
    if c.arms.len() == 0 {
        select_rows(c.q, u, args, db)
    } else {
        match bind_comp(c, args, db) {
            Err(e) => Err(e),
            Ok(b) => {
                let b = used_as(b, u);
                match united(parts(c), args, db) {
                    Err(e) => Err(e),
                    Ok(src) => match after_widen(b, src) {
                        Err(e) => Err(e),
                        Ok(rs) => Ok((b, rs)),
                    },
                }
            },
        }
    }
}

/// A query of which some subquery waits.
pub open spec fn each_rows(b: SQuery, sc: Scope, args: SArgs, db: SDb) -> Acc
    decreases args.subs, 2nat, 0nat,
{
    match first_rows(before(b, sc.len()), db) {
        Err(e) => Err(e),
        Ok(ws) => match widen(ws, args, sc, db) {
            Err(e) => Err(e),
            Ok(src) => after_widen(b, src),
        },
    }
}

/// The query over rows that have their hidden columns.
pub open spec fn after_widen(b: SQuery, src: Seq<SRow>) -> Acc {
    match collect(first_stage(b), src) {
        Err(e) => Err(e),
        Ok(rs) => end_query(rs, b),
    }
}

/// Each row with the values of the subqueries behind it.
pub open spec fn widen(ws: Seq<SRow>, args: SArgs, sc: Scope, db: SDb) -> Acc
    decreases args.subs, 1nat, ws.len(),
{
    if ws.len() == 0 {
        Ok(Seq::empty())
    } else {
        match widen(ws.drop_last(), args, sc, db) {
            Err(e) => Err(e),
            Ok(a) => match sub_vals(args.subs, args.params, args.outer.push(level(sc, ws.last())), db) {
                Err(e) => Err(e),
                Ok(v) => Ok(a.push(ws.last() + v)),
            },
        }
    }
}

/// The values of the subqueries for the row that `outer` ends with. For one that has no hidden column it is NULL, and nothing reads it.
pub open spec fn sub_vals(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb) -> Res<SRow>
    decreases subs, 0nat, 0nat,
{
    if subs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match sub_vals(subs.drop_last(), params, outer, db) {
            Err(e) => Err(e),
            Ok(v) => match sub_val(subs.last(), params, outer, db) {
                Err(e) => Err(e),
                Ok(x) => Ok(v.push(x)),
            },
        }
    }
}

pub open spec fn sub_val(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb) -> Res<SVal>
    decreases s, 0nat, 0nat,
{
    match s {
        SSub::Known { .. } => Ok(Val::Null),
        SSub::Each { of, q, subs } => if of is List {
            Ok(Val::Null)
        } else {
            match comp_rows(q, Some(of), SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok((_, rs)) => one_val(of, rs),
            }
        },
    }
}

// UPDATE and DELETE with a subquery that waits. Which rows change and what they become is asked as a SELECT would be: the new
// row and the old one, for the rows that WHERE leaves.

/// That SELECT over the table `name` with `n` columns: `w` and `out` may read the hidden columns.
#[verifier::opaque]
pub open spec fn change_query(name: Name, n: nat, w: SRExpr, out: Seq<SRExpr>) -> SQuery {
    SQuery {
        tables: seq![name],
        base: n as usize,
        on: always(),
        steps: Seq::empty(),
        pred: w,
        group: None,
        having: always(),
        out: out + own_cols(n),
        desc: Seq::empty(),
        tys: Seq::empty(),
        names: Seq::empty(),
        distinct: false,
        win: SWindow { skip: 0, take: None },
    }
}

/// It bound. `sets` is `None` for DELETE, which has no new rows.
#[verifier::opaque]
pub open spec fn each_bound(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Res<
    (SRExpr, Seq<SRExpr>),
> {
    let sc = scope_of(name, t.schema.cols);
    match hidden_cols(args.subs, args.params, args.outer.push(level(sc, nulls(sc.len()))), sc.len(), db) {
        Err(e) => Err(e),
        Ok(cols) => match bind_change(
            t,
            name,
            match sets {
                Some(s) => s,
                None => Seq::empty(),
            },
            wher,
            args,
            cols,
        ) {
            Err(e) => Err(e),
            Ok((w, out)) => Ok((w, if sets is Some { out } else { Seq::empty() })),
        },
    }
}

pub open spec fn heads(rs: Seq<SRow>, k: nat) -> Seq<SRow> {
    rs.map_values(|r: SRow| r.take(k as int))
}

pub open spec fn tails(rs: Seq<SRow>, k: nat) -> Seq<SRow> {
    rs.map_values(|r: SRow| r.skip(k as int))
}

/// The new rows, which for DELETE have no columns, and the rows that they replace.
#[verifier::opaque]
pub open spec fn each_changes(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Res<
    (Seq<SRow>, Seq<SRow>),
> {
    match each_bound(t, name, sets, wher, args, db) {
        Err(e) => Err(e),
        Ok((w, out)) => match each_rows(
            change_query(name, t.schema.cols.len(), w, out),
            scope_of(name, t.schema.cols),
            args,
            db,
        ) {
            Err(e) => Err(e),
            Ok(both) => Ok((heads(both, out.len()), tails(both, out.len()))),
        },
    }
}

#[verifier::opaque]
pub open spec fn without_rows(rs: Seq<SRow>, gone: Seq<SRow>) -> Seq<SRow> {
    rs.filter(|r: SRow| !gone.contains(r))
}

/// The rows `gone` leave the table `n` together, then those of `new` come in; how many it were.
#[verifier::opaque]
pub open spec fn swapped_rows(db: SDb, n: Name, gone: Seq<SRow>, new: Seq<SRow>) -> Res<(SDb, nat)> {
    match insert_all(db[n].schema, without_rows(db[n].rows, gone), new) {
        Err(e) => Err(e),
        Ok(rs) => Ok((with_rows(db, n, rs), gone.len())),
    }
}

/// What comes in: nothing for DELETE.
pub open spec fn coming(sets: Option<Seq<SSetItem>>, new: Seq<SRow>) -> Seq<SRow> {
    if sets is Some {
        new
    } else {
        Seq::empty()
    }
}

/// UPDATE and DELETE, with the number of rows.
#[verifier::opaque]
pub open spec fn each_sem(table: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match each_changes(db[table], table, sets, wher, args, db) {
            Err(e) => Err(e),
            Ok((new, gone)) => swapped_rows(db, table, gone, coming(sets, new)),
        }
    }
}

/// The value of a subquery that gave `rs`.
pub open spec fn one_val(of: Use, rs: Seq<SRow>) -> Res<SVal> {
    if of is Exists {
        Ok(Val::Bool(rs.len() > 0))
    } else if rs.len() == 0 {
        Ok(Val::Null)
    } else if rs.len() > 1 {
        Err(SqlErr::WrongCount)
    } else {
        Ok(if rs[0].len() > 0 { rs[0][0] } else { Val::Null })
    }
}

/// A subquery before the query around it. Only that its columns are not all there makes it wait.
pub open spec fn known_sub(s: SSubQ, params: Seq<SVal>, db: SDb) -> Res<SSub>
    decreases s,
{
    match known_subs(s.subs, params, db) {
        Err(e) => Err(e),
        Ok(own) => ready_sub(s, own, params, db),
    }
}

/// The same once its own subqueries are known.
pub open spec fn ready_sub(s: SSubQ, own: Seq<SSub>, params: Seq<SVal>, db: SDb) -> Res<SSub> {
    match bind_comp(s.q, top_args(params, own), db) {
        Err(SqlErr::NoSuchColumn) => Ok(SSub::Each { of: s.of, q: s.q, subs: own }),
        Err(e) => Err(e),
        Ok(_) => match comp_rows(s.q, Some(s.of), top_args(params, own), db) {
            Err(e) => Err(e),
            Ok((b, rs)) => Ok(SSub::Known { width: b.tys.len(), ty: first_ty(b.tys), vals: first_vals(rs) }),
        },
    }
}

/// All subqueries of a query, each once and in order, whether or not a value will be needed.
pub open spec fn known_subs(subs: Seq<SSubQ>, params: Seq<SVal>, db: SDb) -> Res<Seq<SSub>>
    decreases subs,
{
    if subs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match known_subs(subs.drop_last(), params, db) {
            Err(e) => Err(e),
            Ok(v) => match known_sub(subs.last(), params, db) {
                Err(e) => Err(e),
                Ok(s) => Ok(v.push(s)),
            },
        }
    }
}

// ---- cost ----

/// The schemas that are read to bind a query.
pub open spec fn bind_reads(q: SSelect, subs: Seq<SSub>) -> nat
    decreases subs, 1nat,
{
    from_len(q) + wait_reads(subs)
}

/// Its SELECTs are bound one after the other.
pub open spec fn parts_reads(ps: Seq<SArm>, subs: Seq<SSub>) -> nat
    decreases subs, 2 + ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        parts_reads(ps.drop_last(), subs) + bind_reads(ps.last().q, subs)
    }
}

pub open spec fn comp_reads(c: SComp, subs: Seq<SSub>) -> nat
    decreases subs, 4 + c.arms.len(),
{
    if c.arms.len() == 0 {
        bind_reads(c.q, subs)
    } else {
        parts_reads(parts(c), subs)
    }
}

pub open spec fn wait_reads(subs: Seq<SSub>) -> nat
    decreases subs, 0nat,
{
    if subs.len() == 0 {
        0
    } else {
        wait_reads(subs.drop_last()) + own_reads(subs.last())
    }
}

pub open spec fn own_reads(s: SSub) -> nat
    decreases s, 0nat,
{
    match s {
        SSub::Known { .. } => 0,
        SSub::Each { of, q, subs } => comp_reads(q, subs),
    }
}

pub open spec fn acc_len(a: Acc) -> nat {
    match a {
        Ok(rs) => rs.len(),
        Err(_) => 0,
    }
}

/// The rows that a query gives; 0 on an error.
pub open spec fn rows_given(r: Res<(SQuery, Seq<SRow>)>) -> nat {
    match r {
        Ok((_, rs)) => rs.len(),
        Err(_) => 0,
    }
}

/// A query: reading its schemas and then `query_cost`, or `each_cost` if a subquery waits.
pub open spec fn select_cost(q: SSelect, u: Option<Use>, args: SArgs, db: SDb) -> Cost
    decreases args.subs, 3nat, 0nat,
{
    after(
        bind_reads(q, args.subs),
        match bind_sel(q, args, db) {
            Err(_) => free_of_charge(),
            Ok((sc, b)) => {
                let b = used_as(b, u);
                if any_waits(args.subs) {
                    each_cost(b, sc, args, db)
                } else {
                    query_cost(b, db)
                }
            },
        },
    )
}

/// One SELECT more, which costs `d` and gives `r`, when `n` rows are there: both are in memory, and twice to find the equal ones.
pub open spec fn part_cost(c: Cost, d: Cost, n: nat, r: Res<(SQuery, Seq<SRow>)>, all: bool) -> Cost {
    let k = n + rows_given(r);
    let twice = !all && r is Ok && (r->Ok_0).0.tys.len() > 0;
    Cost {
        cmps: c.cmps + d.cmps + if twice {
            group_cost(k, (r->Ok_0).0.tys.len() as int)
        } else {
            0
        },
        peak: most(
            n + c.peak,
            k + if twice {
                most(d.peak, k)
            } else {
                d.peak
            },
        ),
        ..then(c, d)
    }
}

pub open spec fn united_cost(ps: Seq<SArm>, args: SArgs, db: SDb) -> Cost
    decreases args.subs, 4nat, ps.len(),
{
    if ps.len() == 0 {
        free_of_charge()
    } else {
        let c = united_cost(ps.drop_last(), args, db);
        match united(ps.drop_last(), args, db) {
            Err(_) => c,
            Ok(a) => part_cost(
                c,
                select_cost(ps.last().q, None, args, db),
                a.len(),
                select_rows(ps.last().q, None, args, db),
                ps.last().all,
            ),
        }
    }
}

/// What is done with the rows `src` of a UNION, which cost `c`.
pub open spec fn ending_cost(b: SQuery, src: Acc, c: Cost) -> Cost {
    match src {
        Err(_) => c,
        Ok(src) => {
            let n = acc_len(collect(first_stage(b), src));
            Cost { cmps: c.cmps + end_cmps(b, n), peak: src.len() + most(c.peak, src.len() + end_peak(b, n)), ..c }
        },
    }
}

/// One SELECT or a UNION. The SELECTs of a UNION are bound twice: all of them before the first is run, and each again when it is.
pub open spec fn comp_cost(c: SComp, u: Option<Use>, args: SArgs, db: SDb) -> Cost
    decreases args.subs, 5nat, 0nat,
{
    if c.arms.len() == 0 {
        select_cost(c.q, u, args, db)
    } else {
        after(
            comp_reads(c, args.subs),
            match bind_comp(c, args, db) {
                Err(_) => free_of_charge(),
                Ok(b) => ending_cost(used_as(b, u), united(parts(c), args, db), united_cost(parts(c), args, db)),
            },
        )
    }
}

/// The first pass gives the rows to run the subqueries for, and those are in memory twice, without the values and with them.
pub open spec fn each_cost(b: SQuery, sc: Scope, args: SArgs, db: SDb) -> Cost
    decreases args.subs, 2nat, 0nat,
{
    let q = before(b, sc.len());
    match first_rows(q, db) {
        Err(_) => first_cost(q, db),
        Ok(ws) => then(first_cost(q, db), widened_cost(b, ws, widen(ws, args, sc, db), widen_cost(ws, args, sc, db))),
    }
}

/// From the rows `ws` on, when to widen them costs `d` and gives `src`.
pub open spec fn widened_cost(b: SQuery, ws: Seq<SRow>, src: Acc, d: Cost) -> Cost {
    let n = match src {
        Err(_) => 0,
        Ok(src) => acc_len(collect(first_stage(b), src)),
    };
    Cost { cmps: d.cmps + end_cmps(b, n), peak: 2 * ws.len() + d.peak + end_peak(b, n), ..d }
}

/// The subqueries that wait, once for each of the rows.
pub open spec fn widen_cost(ws: Seq<SRow>, args: SArgs, sc: Scope, db: SDb) -> Cost
    decreases args.subs, 1nat, ws.len(),
{
    if ws.len() == 0 {
        free_of_charge()
    } else {
        then(
            widen_cost(ws.drop_last(), args, sc, db),
            vals_cost(args.subs, args.params, args.outer.push(level(sc, ws.last())), db),
        )
    }
}

/// Each of them once.
pub open spec fn vals_cost(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb) -> Cost
    decreases subs, 0nat, 0nat,
{
    if subs.len() == 0 {
        free_of_charge()
    } else {
        then(vals_cost(subs.drop_last(), params, outer, db), val_cost(subs.last(), params, outer, db))
    }
}

pub open spec fn val_cost(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb) -> Cost
    decreases s, 0nat, 0nat,
{
    match s {
        SSub::Known { .. } => free_of_charge(),
        SSub::Each { of, q, subs } => if of is List {
            free_of_charge()
        } else {
            let args = SArgs { params, subs, outer };
            let c = comp_cost(q, Some(of), args, db);
            Cost { peak: rows_given(comp_rows(q, Some(of), args, db)) + c.peak, ..c }
        },
    }
}

/// UPDATE and DELETE with a subquery that waits, once the schema is read: the subqueries are bound, the SELECT for the rows runs, and
/// then it costs what it does without them. The old and the new rows are in memory together.
#[verifier::opaque]
pub open spec fn each_ends(table: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Cost {
    let t = db[table];
    let sc = scope_of(table, t.schema.cols);
    let k = t.schema.idx.len();
    after(
        wait_reads(args.subs),
        match each_bound(t, table, sets, wher, args, db) {
            Err(_) => free_of_charge(),
            Ok((w, out)) => {
                let c = each_cost(change_query(table, sc.len(), w, out), sc, args, db);
                match each_changes(t, table, sets, wher, args, db) {
                    Err(_) => c,
                    Ok((new, gone)) => {
                        let n = gone.len();
                        ended(
                            Cost { peak: c.peak + 2 * n, ..then(c, swap_cost(n, k, sets is Some)) },
                            swapped_rows(db, table, gone, coming(sets, new)),
                            table,
                            2 * n,
                            coming(sets, new).len(),
                            if sets is Some && keeps_key(t.schema, out) {
                                Seq::empty()
                            } else {
                                gone
                            },
                            n,
                        )
                    },
                }
            },
        },
    )
}

/// `n` rows of a table with `k` indexes replaced, or taken out. On a wrong new row the same is done backwards.
pub open spec fn swap_cost(n: nat, k: nat, update: bool) -> Cost {
    if update {
        Cost { reads: n + 5 * (n * k), writes: 4 * (n * (1 + k)), ..free_of_charge() }
    } else {
        Cost { reads: n * k, writes: n * (1 + k), ..free_of_charge() }
    }
}

/// The values that are held for a statement.
pub open spec fn vals_held(v: Seq<SSub>) -> nat
    decreases v, 0nat,
{
    if v.len() == 0 {
        0
    } else {
        vals_held(v.drop_last()) + sub_held(v.last())
    }
}

pub open spec fn sub_held(s: SSub) -> nat
    decreases s, 1nat,
{
    match s {
        SSub::Known { width, ty, vals } => vals.len(),
        SSub::Each { of, q, subs } => vals_held(subs),
    }
}

/// `ready_sub`: a query whose values are sorted, or, if it waits, only the schemas read to find that out.
pub open spec fn ready_cost(s: SSubQ, own: Seq<SSub>, params: Seq<SVal>, db: SDb) -> Cost {
    let args = top_args(params, own);
    let c = comp_cost(s.q, Some(s.of), args, db);
    Cost { cmps: c.cmps + sort_cost(rows_given(comp_rows(s.q, Some(s.of), args, db))), ..c }
}

pub open spec fn known_cost(s: SSubQ, params: Seq<SVal>, db: SDb) -> Cost
    decreases s,
{
    let c = knowns_cost(s.subs, params, db);
    match known_subs(s.subs, params, db) {
        Err(_) => c,
        Ok(own) => {
            let d = ready_cost(s, own, params, db);
            let n = match ready_sub(s, own, params, db) {
                Ok(k) => sub_held(k),
                Err(_) => 0,
            };
            then(c, Cost { peak: vals_held(own) + n + d.peak, ..d })
        },
    }
}

/// The subqueries that can be run before, one after the other. `peak` counts the values of those before.
pub open spec fn knowns_cost(subs: Seq<SSubQ>, params: Seq<SVal>, db: SDb) -> Cost
    decreases subs,
{
    if subs.len() == 0 {
        free_of_charge()
    } else {
        let c = knowns_cost(subs.drop_last(), params, db);
        match known_subs(subs.drop_last(), params, db) {
            Err(_) => c,
            Ok(v) => {
                let d = known_cost(subs.last(), params, db);
                then(c, Cost { peak: vals_held(v) + d.peak, ..d })
            },
        }
    }
}

// ---- the definitions as equations, for proofs in which the recursion itself is hidden ----

pub proof fn lemma_bind_sel(q: SSelect, args: SArgs, db: SDb)
    ensures
        bind_sel(q, args, db) == match bind_from(q, args, db) {
            Err(e) => Err(e),
            Ok(f) => match hidden_cols(args.subs, args.params, args.outer.push(level(f.scope, nulls(f.scope.len()))), f.scope.len(), db) {
                Err(e) => Err(e),
                Ok(cols) => match bind_select(q, args, cols, db) {
                    Err(e) => Err(e),
                    Ok(b) => Ok((f.scope, b)),
                },
            },
        },
        bind_reads(q, args.subs) == from_len(q) + wait_reads(args.subs),
{
    hide(bind_from);
    hide(bind_select);
    hide(from_len);
}

pub proof fn lemma_hidden_col(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, at: usize, db: SDb)
    ensures
        s is Known ==> hidden_col(s, params, outer, at, db) == Ok::<Hidden, SqlErr>(None),
        s matches SSub::Each { of, q, subs } ==> hidden_col(s, params, outer, at, db) == if of is List {
            Ok(None)
        } else {
            match bind_comp(q, SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok(b) => if of is Exists {
                    Ok(Some((at, Some(Ty::Bool))))
                } else if b.tys.len() != 1 {
                    Err(SqlErr::WrongCount)
                } else {
                    Ok(Some((at, b.tys[0])))
                },
            }
        } && own_reads(s) == comp_reads(q, subs),
{
}

pub proof fn lemma_sub_val(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb)
    ensures
        s is Known ==> sub_val(s, params, outer, db) == Ok::<SVal, SqlErr>(Val::Null) && val_cost(s, params, outer, db) == free_of_charge(),
        s matches SSub::Each { of, q, subs } ==> if of is List {
            sub_val(s, params, outer, db) == Ok::<SVal, SqlErr>(Val::Null) && val_cost(s, params, outer, db) == free_of_charge()
        } else {
            let args = SArgs { params, subs, outer };
            let r = comp_rows(q, Some(of), args, db);
            let c = comp_cost(q, Some(of), args, db);
            &&& sub_val(s, params, outer, db) == match r {
                Err(e) => Err(e),
                Ok((_, rs)) => one_val(of, rs),
            }
            &&& val_cost(s, params, outer, db) == (Cost { peak: rows_given(r) + c.peak, ..c })
        },
{
}

pub proof fn lemma_select_rows(q: SSelect, u: Option<Use>, args: SArgs, db: SDb)
    ensures
        match bind_sel(q, args, db) {
            Err(e) => {
                &&& select_rows(q, u, args, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e)
                &&& select_cost(q, u, args, db) == after(bind_reads(q, args.subs), free_of_charge())
            },
            Ok((sc, b)) => {
                let b = used_as(b, u);
                let r = if any_waits(args.subs) { each_rows(b, sc, args, db) } else { run_query(b, db) };
                let c = if any_waits(args.subs) { each_cost(b, sc, args, db) } else { query_cost(b, db) };
                &&& select_rows(q, u, args, db) == match r {
                    Err(e) => Err(e),
                    Ok(rs) => Ok((b, rs)),
                }
                &&& select_cost(q, u, args, db) == after(bind_reads(q, args.subs), c)
            },
        },
{
    hide(run_query);
    hide(query_cost);
}

pub proof fn lemma_one_comp(c: SComp, u: Option<Use>, args: SArgs, db: SDb)
    requires
        c.arms.len() == 0,
    ensures
        bind_comp(c, args, db) == match bind_sel(c.q, args, db) {
            Err(e) => Err(e),
            Ok((_, b)) => Ok(b),
        },
        comp_reads(c, args.subs) == bind_reads(c.q, args.subs),
        comp_rows(c, u, args, db) == select_rows(c.q, u, args, db),
        comp_cost(c, u, args, db) == select_cost(c.q, u, args, db),
{
}

/// Of functions that call each other none may be hidden where one is unfolded.
#[verifier::spinoff_prover]
pub proof fn lemma_union_bind(c: SComp, args: SArgs, db: SDb)
    requires
        c.arms.len() > 0,
    ensures
        bind_comp(c, args, db) == match bind_parts(parts(c), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => bind_ending(c.order, c.limit, tys, names, args),
        },
        comp_reads(c, args.subs) == parts_reads(parts(c), args.subs),
{
    hide(bind_ending);
    hide(parts);
}

#[verifier::spinoff_prover]
pub proof fn lemma_union_rows(c: SComp, u: Option<Use>, args: SArgs, db: SDb)
    requires
        c.arms.len() > 0,
    ensures
        comp_rows(c, u, args, db) == match bind_comp(c, args, db) {
            Err(e) => Err(e),
            Ok(b) => {
                let b = used_as(b, u);
                match united(parts(c), args, db) {
                    Err(e) => Err(e),
                    Ok(src) => match after_widen(b, src) {
                        Err(e) => Err(e),
                        Ok(rs) => Ok((b, rs)),
                    },
                }
            },
        },
{
    hide(after_widen);
    hide(bind_comp);
    hide(used_as);
    hide(parts);
}

#[verifier::spinoff_prover]
pub proof fn lemma_union_cost(c: SComp, u: Option<Use>, args: SArgs, db: SDb)
    requires
        c.arms.len() > 0,
    ensures
        comp_cost(c, u, args, db) == after(
            comp_reads(c, args.subs),
            match bind_comp(c, args, db) {
                Err(_) => free_of_charge(),
                Ok(b) => ending_cost(used_as(b, u), united(parts(c), args, db), united_cost(parts(c), args, db)),
            },
        ),
{
    hide(after);
    hide(bind_comp);
    hide(comp_reads);
    hide(ending_cost);
    hide(united);
    hide(used_as);
    hide(parts);
}

pub proof fn lemma_union(c: SComp, u: Option<Use>, args: SArgs, db: SDb)
    requires
        c.arms.len() > 0,
    ensures
        bind_comp(c, args, db) == match bind_parts(parts(c), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => bind_ending(c.order, c.limit, tys, names, args),
        },
        comp_reads(c, args.subs) == parts_reads(parts(c), args.subs),
        match bind_comp(c, args, db) {
            Err(e) => {
                &&& comp_rows(c, u, args, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e)
                &&& comp_cost(c, u, args, db) == after(comp_reads(c, args.subs), free_of_charge())
            },
            Ok(b) => {
                let b = used_as(b, u);
                let r = united(parts(c), args, db);
                &&& comp_rows(c, u, args, db) == match r {
                    Err(e) => Err(e),
                    Ok(src) => match after_widen(b, src) {
                        Err(e) => Err(e),
                        Ok(rs) => Ok((b, rs)),
                    },
                }
                &&& comp_cost(c, u, args, db) == after(comp_reads(c, args.subs), ending_cost(b, r, united_cost(parts(c), args, db)))
            },
        },
{
    hide(after);
    hide(after_widen);
    hide(bind_comp);
    hide(bind_parts);
    hide(bind_ending);
    hide(comp_cost);
    hide(comp_reads);
    hide(comp_rows);
    hide(ending_cost);
    hide(parts);
    hide(parts_reads);
    hide(united);
    hide(united_cost);
    hide(used_as);
    lemma_union_bind(c, args, db);
    lemma_union_rows(c, u, args, db);
    lemma_union_cost(c, u, args, db);
}

pub proof fn lemma_parts_last(ps: Seq<SArm>, args: SArgs, db: SDb)
    requires
        ps.len() > 0,
    ensures
        ps.len() == 1 ==> bind_parts(ps, args, db) == match bind_sel(ps[0].q, args, db) {
            Err(e) => Err(e),
            Ok((_, b)) => Ok((b.tys, b.names)),
        },
        ps.len() > 1 ==> bind_parts(ps, args, db) == match bind_parts(ps.drop_last(), args, db) {
            Err(e) => Err(e),
            Ok((tys, names)) => match bind_sel(ps.last().q, args, db) {
                Err(e) => Err(e),
                Ok((_, b)) => if b.tys.len() != tys.len() {
                    Err(SqlErr::WrongCount)
                } else if !same_tys(tys, b.tys) {
                    Err(SqlErr::WrongType)
                } else {
                    Ok((Seq::new(tys.len(), |i: int| both_ty(tys[i], b.tys[i])), names))
                },
            },
        },
        parts_reads(ps, args.subs) == parts_reads(ps.drop_last(), args.subs) + bind_reads(ps.last().q, args.subs),
{
}

pub proof fn lemma_united_last(ps: Seq<SArm>, args: SArgs, db: SDb)
    requires
        ps.len() > 0,
    ensures
        ({
            let c = united_cost(ps.drop_last(), args, db);
            let r = select_rows(ps.last().q, None, args, db);
            match united(ps.drop_last(), args, db) {
                Err(e) => united(ps, args, db) == Err::<Seq<SRow>, SqlErr>(e) && united_cost(ps, args, db) == c,
                Ok(a) => {
                    &&& united(ps, args, db) == match r {
                        Err(e) => Err(e),
                        Ok((b, rs)) => union_with(a, rs, ps.last().all, b.tys.len()),
                    }
                    &&& united_cost(ps, args, db) == part_cost(c, select_cost(ps.last().q, None, args, db), a.len(), r, ps.last().all)
                },
            }
        }),
{
    hide(union_with);
    hide(part_cost);
}

pub proof fn lemma_each_rows(b: SQuery, sc: Scope, args: SArgs, db: SDb)
    ensures
        ({
            let q = before(b, sc.len());
            match first_rows(q, db) {
                Err(e) => each_rows(b, sc, args, db) == Err::<Seq<SRow>, SqlErr>(e) && each_cost(b, sc, args, db) == first_cost(q, db),
                Ok(ws) => {
                    let r = widen(ws, args, sc, db);
                    &&& each_rows(b, sc, args, db) == match r {
                        Err(e) => Err(e),
                        Ok(src) => after_widen(b, src),
                    }
                    &&& each_cost(b, sc, args, db) == then(first_cost(q, db), widened_cost(b, ws, r, widen_cost(ws, args, sc, db)))
                },
            }
        }),
{
    hide(first_rows);
    hide(first_cost);
    hide(after_widen);
    hide(widened_cost);
    hide(each_rows);
    hide(each_cost);
    lemma_each_answer(b, sc, args, db);
    lemma_each_price(b, sc, args, db);
}

/// Its first half.
proof fn lemma_each_answer(b: SQuery, sc: Scope, args: SArgs, db: SDb)
    ensures
        each_rows(b, sc, args, db) == match first_rows(before(b, sc.len()), db) {
            Err(e) => Err(e),
            Ok(ws) => match widen(ws, args, sc, db) {
                Err(e) => Err(e),
                Ok(src) => after_widen(b, src),
            },
        },
{
    hide(first_rows);
    hide(after_widen);
}

/// Its second half.
proof fn lemma_each_price(b: SQuery, sc: Scope, args: SArgs, db: SDb)
    ensures
        ({
            let q = before(b, sc.len());
            each_cost(b, sc, args, db) == match first_rows(q, db) {
                Err(_) => first_cost(q, db),
                Ok(ws) => then(first_cost(q, db), widened_cost(b, ws, widen(ws, args, sc, db), widen_cost(ws, args, sc, db))),
            }
        }),
{
    hide(first_rows);
    hide(first_cost);
    hide(widened_cost);
}

pub proof fn lemma_hidden_last(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, n: nat, db: SDb)
    requires
        subs.len() > 0,
    ensures
        hidden_cols(subs, params, outer, n, db) == match hidden_cols(subs.drop_last(), params, outer, n, db) {
            Err(e) => Err(e),
            Ok(v) => match hidden_col(subs.last(), params, outer, (n + v.len()) as usize, db) {
                Err(e) => Err(e),
                Ok(h) => Ok(v.push(h)),
            },
        },
        wait_reads(subs) == wait_reads(subs.drop_last()) + own_reads(subs.last()),
{
}

pub proof fn lemma_vals_last(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb)
    requires
        subs.len() > 0,
    ensures
        sub_vals(subs, params, outer, db) == match sub_vals(subs.drop_last(), params, outer, db) {
            Err(e) => Err(e),
            Ok(v) => match sub_val(subs.last(), params, outer, db) {
                Err(e) => Err(e),
                Ok(x) => Ok(v.push(x)),
            },
        },
        vals_cost(subs, params, outer, db) == then(vals_cost(subs.drop_last(), params, outer, db), val_cost(subs.last(), params, outer, db)),
{
}

pub proof fn lemma_known_last(w: Seq<SSubQ>, ps: Seq<SVal>, db: SDb)
    requires
        w.len() > 0,
    ensures
        known_subs(w, ps, db) == match known_subs(w.drop_last(), ps, db) {
            Err(e) => Err(e),
            Ok(v) => match known_sub(w.last(), ps, db) {
                Err(e) => Err(e),
                Ok(s) => Ok(v.push(s)),
            },
        },
        knowns_cost(w, ps, db) == match known_subs(w.drop_last(), ps, db) {
            Err(_) => knowns_cost(w.drop_last(), ps, db),
            Ok(v) => {
                let d = known_cost(w.last(), ps, db);
                then(knowns_cost(w.drop_last(), ps, db), Cost { peak: vals_held(v) + d.peak, ..d })
            },
        },
{
    hide(vals_held);
}

pub proof fn lemma_held(v: Seq<SSub>, s: SSub)
    ensures
        vals_held(v.push(s)) == vals_held(v) + sub_held(s),
        s matches SSub::Known { width, ty, vals } ==> sub_held(s) == vals.len(),
        s matches SSub::Each { of, q, subs } ==> sub_held(s) == vals_held(subs),
        vals_held(Seq::empty()) == 0,
{
    assert(v.push(s).drop_last() =~= v);
}

} // verus!
