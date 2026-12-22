//! What a subquery means, and what it costs. One that can be bound without the query around it is run once, before that. Another is
//! run for each row of that query, after those conjuncts of WHERE that need no such subquery, and its value stands behind the row in
//! a hidden column.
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
            match bind_sel(q, SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok((_, b)) => if of is Exists {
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
            match select_rows(q, Some(of), SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok((_, rs)) => one_val(of, rs),
            }
        },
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
    match bind_sel(s.q, top_args(params, own), db) {
        Err(SqlErr::NoSuchColumn) => Ok(SSub::Each { of: s.of, q: s.q, subs: own }),
        Err(e) => Err(e),
        Ok(_) => match select_rows(s.q, Some(s.of), top_args(params, own), db) {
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
        SSub::Each { of, q, subs } => bind_reads(q, subs),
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
            let c = select_cost(q, Some(of), args, db);
            Cost { peak: rows_given(select_rows(q, Some(of), args, db)) + c.peak, ..c }
        },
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
    let c = select_cost(s.q, Some(s.of), args, db);
    Cost { cmps: c.cmps + sort_cost(rows_given(select_rows(s.q, Some(s.of), args, db))), ..c }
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
            match bind_sel(q, SArgs { params, subs, outer }, db) {
                Err(e) => Err(e),
                Ok((_, b)) => if of is Exists {
                    Ok(Some((at, Some(Ty::Bool))))
                } else if b.tys.len() != 1 {
                    Err(SqlErr::WrongCount)
                } else {
                    Ok(Some((at, b.tys[0])))
                },
            }
        } && own_reads(s) == bind_reads(q, subs),
{
}

pub proof fn lemma_sub_val(s: SSub, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb)
    ensures
        s is Known ==> sub_val(s, params, outer, db) == Ok::<SVal, SqlErr>(Val::Null) && val_cost(s, params, outer, db) == free_of_charge(),
        s matches SSub::Each { of, q, subs } ==> if of is List {
            sub_val(s, params, outer, db) == Ok::<SVal, SqlErr>(Val::Null) && val_cost(s, params, outer, db) == free_of_charge()
        } else {
            let args = SArgs { params, subs, outer };
            let r = select_rows(q, Some(of), args, db);
            let c = select_cost(q, Some(of), args, db);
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
