//! No statement but CREATE INDEX and DROP INDEX tells which indexes there are, but for what is UNIQUE: on databases that differ in
//! their other indexes only, it gives the same result, and databases that differ in those only.
use crate::ast::*;
use crate::cases::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// A UNIQUE index forbids that two rows have the same in the columns `cs`.
pub open spec fn uniq_on(idx: Seq<SIndex>, cs: Seq<usize>) -> bool {
    exists|k: int| 0 <= k < idx.len() && (#[trigger] idx[k]).uniq && idx[k].cols == cs
}

/// The same columns, the same primary key, and the same is UNIQUE.
pub open spec fn alike_schemas(a: SSchema, b: SSchema) -> bool {
    a.cols == b.cols && a.pk == b.pk && a.checks == b.checks && forall|cs: Seq<usize>| #[trigger] uniq_on(a.idx, cs) <==> uniq_on(b.idx, cs)
}

/// `a` and `b` differ in their indexes that are not UNIQUE at most.
pub open spec fn alike(a: SDb, b: SDb) -> bool {
    &&& forall|n: Name| #[trigger] a.dom().contains(n) <==> b.dom().contains(n)
    &&& forall|n: Name| #[trigger] a.dom().contains(n) ==> a[n].rows == b[n].rows && alike_schemas(a[n].schema, b[n].schema)
}

/// The same error, or the same result with databases that are alike.
pub open spec fn alike_ends(x: Res<(SDb, SOut)>, y: Res<(SDb, SOut)>) -> bool {
    match (x, y) {
        (Ok(v), Ok(w)) => v.1 == w.1 && alike(v.0, w.0),
        (Err(e), Err(f)) => e == f,
        _ => false,
    }
}

proof fn lemma_blind_insert_key(a: SSchema, b: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        alike_schemas(a, b),
    ensures
        insert_key(a, rs, r) == insert_key(b, rs, r),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_blind_insert_key(a, b, rs.drop_last(), r);
    }
}

/// What one forbids the other does.
proof fn lemma_blind_clash(a: SSchema, b: SSchema, rs: Seq<SRow>, r: SRow)
    requires
        alike_schemas(a, b),
        taken(a, rs, r),
    ensures
        taken(b, rs, r),
{
    if has_key(a, rs, key_of(a, r)) {
        let i = choose|i: int| 0 <= i < rs.len() && key_of(a, #[trigger] rs[i]) == key_of(a, r);
        assert(key_of(b, rs[i]) == key_of(b, r));
    } else {
        let k = choose|k: int| 0 <= k < a.idx.len() && clashes(#[trigger] a.idx[k], rs, r);
        let x = a.idx[k];
        let i = choose|i: int| 0 <= i < rs.len() && #[trigger] clash(x, rs[i], r);
        assert(uniq_on(a.idx, x.cols));
        assert(uniq_on(b.idx, x.cols));
        let j = choose|j: int| 0 <= j < b.idx.len() && (#[trigger] b.idx[j]).uniq && b.idx[j].cols == x.cols;
        assert(clash(b.idx[j], rs[i], r));
        assert(clashes(b.idx[j], rs, r));
    }
}

proof fn lemma_blind_insert_all(a: SSchema, b: SSchema, rs: Seq<SRow>, new: Seq<SRow>)
    requires
        alike_schemas(a, b),
    ensures
        insert_all(a, rs, new) == insert_all(b, rs, new),
    decreases new.len(),
{
    if new.len() > 0 {
        lemma_blind_insert_key(a, b, rs, new[0]);
        if taken(a, rs, new[0]) {
            lemma_blind_clash(a, b, rs, new[0]);
        }
        if taken(b, rs, new[0]) {
            lemma_blind_clash(b, a, rs, new[0]);
        }
        lemma_blind_insert_all(a, b, insert_key(a, rs, new[0]), new.skip(1));
    }
}

/// All tables of a FROM clause exist.
spec fn known(ts: Seq<Name>, db: SDb) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> db.dom().contains(#[trigger] ts[i])
}

spec fn all_known(tables: Seq<Name>, steps: Seq<SStep>, a: SDb) -> bool {
    &&& known(tables, a)
    &&& forall|i: int| 0 <= i < steps.len() ==> a.dom().contains((#[trigger] steps[i]).table)
}

proof fn lemma_blind_table(f: SFrom, t: STableRef, on: Option<SExpr>, kind: JoinKind, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(f.tables, f.steps, a),
    ensures
        add_table(f, t, on, kind, args, a) == add_table(f, t, on, kind, args, b),
        add_table(f, t, on, kind, args, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
{
    hide(bind_cond);
    assert(a.dom().contains(t.table) <==> b.dom().contains(t.table));
}

proof fn lemma_blind_joins(f: SFrom, js: Seq<SJoinItem>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(f.tables, f.steps, a),
    ensures
        add_joins(f, js, args, a) == add_joins(f, js, args, b),
        add_joins(f, js, args, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
    decreases js.len(),
{
    hide(add_table);
    if js.len() > 0 {
        lemma_blind_table(f, js[0].t, js[0].on, js[0].kind, args, a, b);
        if let Ok(g) = add_table(f, js[0].t, js[0].on, js[0].kind, args, a) {
            lemma_blind_joins(g, js.skip(1), args, a, b);
        }
    }
}

proof fn lemma_blind_from(q: SSelect, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_from(q, args, a) == bind_from(q, args, b),
        bind_from(q, args, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
{
    hide(add_table);
    hide(add_joins);
    if let Some(t) = q.from {
        lemma_blind_table(from0(), t, None, JoinKind::Comma, args, a, b);
        if let Ok(f) = add_table(from0(), t, None, JoinKind::Comma, args, a) {
            lemma_blind_joins(f, q.joins, args, a, b);
        }
    }
}

proof fn lemma_blind_bind(q: SSelect, args: SArgs, cols: Seq<Hidden>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_select(q, args, cols, a) == bind_select(q, args, cols, b),
        bind_select(q, args, cols, a) matches Ok(g) ==> all_known(g.tables, g.steps, a),
{
    hide(bind_from);
    hide(bind_cond);
    hide(bind_group);
    hide(bind_order);
    hide(bind_items);
    hide(is_grouped);
    hide(bind_limit);
    lemma_blind_from(q, args, a, b);
}

proof fn lemma_blind_rows(ws: Seq<SRow>, s: SStep, a: SDb, b: SDb)
    requires
        alike(a, b),
        a.dom().contains(s.table),
    ensures
        join_rows(ws, s, a) == join_rows(ws, s, b),
    decreases ws.len(),
{
    hide(cross);
    hide(collect);
    if ws.len() > 0 {
        lemma_blind_rows(ws.drop_last(), s, a, b);
    }
}

proof fn lemma_blind_steps(ws: Seq<SRow>, steps: Seq<SStep>, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(Seq::empty(), steps, a),
    ensures
        join_steps(ws, steps, a) == join_steps(ws, steps, b),
    decreases steps.len(),
{
    hide(join_rows);
    hide(alone);
    if steps.len() > 0 {
        lemma_blind_rows(ws, steps[0], a, b);
        assert(a.dom().contains(steps[0].table));
        assert forall|i: int| 0 <= i < steps.skip(1).len() implies a.dom().contains((#[trigger] steps.skip(1)[i]).table) by {
            assert(steps.skip(1)[i] == steps[i + 1]);
        }
        if let Ok(r) = join_step(ws, steps[0], a) {
            lemma_blind_steps(r, steps.skip(1), a, b);
        }
    }
}

proof fn lemma_blind_run(q: SQuery, a: SDb, b: SDb)
    requires
        alike(a, b),
        all_known(q.tables, q.steps, a),
    ensures
        run_query(q, a) == run_query(q, b),
        first_rows(q, a) == first_rows(q, b),
{
    hide(cross);
    hide(collect);
    hide(group_rows);
    hide(finish);
    hide(join_steps);
    hide(end_query);
    if let Ok(ws) = collect(base_stage(q), product(q, a)) {
        lemma_blind_steps(ws, q.steps, a, b);
    }
    assert(q.tables.map_values(|n: Name| a[n].rows) =~= q.tables.map_values(|n: Name| b[n].rows));
}

proof fn lemma_blind_sel(q: SSelect, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_sel(q, args, a) == bind_sel(q, args, b),
        bind_sel(q, args, a) matches Ok((_, g)) ==> all_known(g.tables, g.steps, a),
    decreases args.subs, 1nat,
{
    hide(bind_from);
    hide(bind_select);
    lemma_blind_from(q, args, a, b);
    if let Ok(f) = bind_from(q, args, a) {
        let outer = args.outer.push(level(f.scope, nulls(f.scope.len())));
        lemma_blind_hidden(args.subs, args.params, outer, f.scope.len(), a, b);
        if let Ok(cols) = hidden_cols(args.subs, args.params, outer, f.scope.len(), a) {
            lemma_blind_bind(q, args, cols, a, b);
        }
    }
}

proof fn lemma_blind_parts(ps: Seq<SArm>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_parts(ps, args, a) == bind_parts(ps, args, b),
    decreases args.subs, 2 + ps.len(),
{
    hide(bind_sel);
    if ps.len() > 0 {
        lemma_parts_last(ps, args, a);
        lemma_parts_last(ps, args, b);
        lemma_blind_sel(ps[0].q, args, a, b);
        lemma_blind_sel(ps.last().q, args, a, b);
        if ps.len() > 1 {
            lemma_blind_parts(ps.drop_last(), args, a, b);
        }
    }
}

proof fn lemma_blind_comp(c: SComp, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        bind_comp(c, args, a) == bind_comp(c, args, b),
    decreases args.subs, 4 + c.arms.len(),
{
    hide(bind_sel);
    hide(bind_parts);
    hide(bind_comp);
    hide(bind_ending);
    hide(parts);
    hide(comp_rows);
    hide(comp_cost);
    hide(comp_reads);
    hide(parts_reads);
    if c.arms.len() == 0 {
        lemma_one_comp(c, None, args, a);
        lemma_one_comp(c, None, args, b);
        lemma_blind_sel(c.q, args, a, b);
    } else {
        lemma_union_bind(c, args, a);
        lemma_union_bind(c, args, b);
        assert(parts(c).len() == c.arms.len() + 1) by {
            reveal(parts);
        }
        lemma_blind_parts(parts(c), args, a, b);
    }
}

proof fn lemma_blind_united(ps: Seq<SArm>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        united(ps, args, a) == united(ps, args, b),
    decreases args.subs, 4nat, ps.len(),
{
    hide(select_rows);
    if ps.len() > 0 {
        lemma_united_last(ps, args, a);
        lemma_united_last(ps, args, b);
        lemma_blind_united(ps.drop_last(), args, a, b);
        lemma_blind_select(ps.last().q, None, args, a, b);
    }
}

proof fn lemma_blind_comp_rows(c: SComp, u: Option<Use>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        comp_rows(c, u, args, a) == comp_rows(c, u, args, b),
    decreases args.subs, 5nat, 0nat,
{
    hide(select_rows);
    hide(bind_comp);
    hide(united);
    hide(comp_rows);
    if c.arms.len() == 0 {
        lemma_one_comp(c, u, args, a);
        lemma_one_comp(c, u, args, b);
        lemma_blind_select(c.q, u, args, a, b);
    } else {
        lemma_union(c, u, args, a);
        lemma_union(c, u, args, b);
        lemma_blind_comp(c, args, a, b);
        lemma_blind_united(parts(c), args, a, b);
    }
}

proof fn lemma_blind_hidden(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, n: nat, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        hidden_cols(subs, params, outer, n, a) == hidden_cols(subs, params, outer, n, b),
    decreases subs, 0nat,
{
    hide(hidden_cols);
    hide(hidden_col);
    hide(bind_comp);
    if subs.len() > 0 {
        lemma_hidden_last(subs, params, outer, n, a);
        lemma_hidden_last(subs, params, outer, n, b);
        if let Ok(v) = hidden_cols(subs.drop_last(), params, outer, n, a) {
            lemma_hidden_col(subs.last(), params, outer, (n + v.len()) as usize, a);
            lemma_hidden_col(subs.last(), params, outer, (n + v.len()) as usize, b);
        }
        lemma_blind_hidden(subs.drop_last(), params, outer, n, a, b);
        if let SSub::Each { of, q, subs: own } = subs.last() {
            lemma_blind_comp(q, SArgs { params, subs: own, outer }, a, b);
        }
    } else {
        reveal(hidden_cols);
    }
}

proof fn lemma_blind_select(q: SSelect, u: Option<Use>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        select_rows(q, u, args, a) == select_rows(q, u, args, b),
    decreases args.subs, 3nat, 0nat,
{
    hide(select_rows);
    hide(each_rows);
    hide(widen);
    hide(bind_sel);
    hide(used_as);
    hide(run_query);
    hide(first_rows);
    hide(after_widen);
    lemma_blind_sel(q, args, a, b);
    lemma_select_rows(q, u, args, a);
    lemma_select_rows(q, u, args, b);
    if let Ok((sc, g)) = bind_sel(q, args, a) {
        assert(used_as(g, u).tables == g.tables && used_as(g, u).steps == g.steps) by {
            reveal(used_as);
        }
        let g = used_as(g, u);
        lemma_each_rows(g, sc, args, a);
        lemma_each_rows(g, sc, args, b);
        lemma_blind_run(g, a, b);
        lemma_blind_run(before(g, sc.len()), a, b);
        if any_waits(args.subs) {
            if let Ok(ws) = first_rows(before(g, sc.len()), a) {
                lemma_blind_widen(ws, args, sc, a, b);
            }
            assert(each_rows(g, sc, args, a) == each_rows(g, sc, args, b));
        }
    }
}

proof fn lemma_blind_widen(ws: Seq<SRow>, args: SArgs, sc: Scope, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        widen(ws, args, sc, a) == widen(ws, args, sc, b),
    decreases args.subs, 1nat, ws.len(),
{
    if ws.len() > 0 {
        lemma_blind_widen(ws.drop_last(), args, sc, a, b);
        lemma_blind_vals(args.subs, args.params, args.outer.push(level(sc, ws.last())), a, b);
    }
}

proof fn lemma_blind_vals(subs: Seq<SSub>, params: Seq<SVal>, outer: Seq<SLevel>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        sub_vals(subs, params, outer, a) == sub_vals(subs, params, outer, b),
    decreases subs, 0nat, 0nat,
{
    hide(sub_vals);
    hide(one_val);
    hide(comp_cost);
    hide(val_cost);
    hide(vals_cost);
    hide(sub_val);
    hide(comp_rows);
    if subs.len() > 0 {
        lemma_vals_last(subs, params, outer, a);
        lemma_vals_last(subs, params, outer, b);
        lemma_sub_val(subs.last(), params, outer, a);
        lemma_sub_val(subs.last(), params, outer, b);
        lemma_blind_vals(subs.drop_last(), params, outer, a, b);
        if let SSub::Each { of, q, subs: own } = subs.last() {
            lemma_blind_comp_rows(q, Some(of), SArgs { params, subs: own, outer }, a, b);
        }
    } else {
        reveal(sub_vals);
    }
}

proof fn lemma_blind_sub(s: SSubQ, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        known_sub(s, params, a) == known_sub(s, params, b),
    decreases s,
{
    hide(bind_comp);
    hide(comp_rows);
    hide(first_vals);
    lemma_blind_subs(s.subs, params, a, b);
    if let Ok(own) = known_subs(s.subs, params, a) {
        lemma_blind_comp(s.q, top_args(params, own), a, b);
        lemma_blind_comp_rows(s.q, Some(s.of), top_args(params, own), a, b);
    }
}

proof fn lemma_blind_subs(subs: Seq<SSubQ>, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        known_subs(subs, params, a) == known_subs(subs, params, b),
    decreases subs,
{
    if subs.len() > 0 {
        lemma_blind_subs(subs.drop_last(), params, a, b);
        lemma_blind_sub(subs.last(), params, a, b);
    }
}

pub proof fn lemma_indexes_do_not_show(q: SStmt, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        !(q is CreateIndex),
        !(q is DropIndex),
        q matches SStmt::With { main, .. } ==> !(*main is CreateIndex) && !(*main is DropIndex),
    ensures
        alike_ends(sem(q, params, a), sem(q, params, b)),
{
    hide(sem_one);
    if let SStmt::With { subs, main } = q {
        lemma_blind_subs(subs, params, a, b);
        if let Ok(v) = known_subs(subs, params, a) {
            lemma_blind_one(*main, top_args(params, v), a, b);
        }
    } else {
        lemma_blind_one(q, no_subs(params), a, b);
    }
}

proof fn lemma_blind_plan_select(s: SSchema, t: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        s.cols == t.cols,
    ensures
        plan_select(s, name, cols, q, args, a) == plan_select(t, name, cols, q, args, b),
{
    hide(comp_rows);
    hide(bind_comp);
    lemma_blind_comp(q, args, a, b);
    lemma_blind_comp_rows(q, None, args, a, b);
}

proof fn lemma_blind_unique_cols(a: SSchema, b: SSchema, cs: Seq<usize>)
    requires
        alike_schemas(a, b),
        unique_cols(a, cs),
    ensures
        unique_cols(b, cs),
{
    if !same_cols(cs, a.pk) {
        let k = choose|k: int| 0 <= k < a.idx.len() && (#[trigger] a.idx[k]).uniq && same_cols(cs, a.idx[k].cols);
        let x = a.idx[k];
        assert(uniq_on(a.idx, x.cols));
        assert(uniq_on(b.idx, x.cols));
        let j = choose|j: int| 0 <= j < b.idx.len() && (#[trigger] b.idx[j]).uniq && b.idx[j].cols == x.cols;
        assert(same_cols(cs, b.idx[j].cols));
    }
}

proof fn lemma_blind_bind_on(s: STable, t: STable, name: Name, on: SOn, args: SArgs)
    requires
        alike_schemas(s.schema, t.schema),
    ensures
        bind_on(s, name, on, args) == bind_on(t, name, on, args),
{
    hide(bind_cols);
    hide(bind_vals);
    hide(bind_cond);
    hide(unique_cols);
    reveal(bind_on);
    if let Ok(cs) = bind_cols(scope_of(name, s.schema.cols), on.cols) {
        if unique_cols(s.schema, cs) {
            lemma_blind_unique_cols(s.schema, t.schema, cs);
        }
        if unique_cols(t.schema, cs) {
            lemma_blind_unique_cols(t.schema, s.schema, cs);
        }
    }
}

proof fn lemma_blind_up_step(s: STable, t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    requires
        alike_schemas(s.schema, t.schema),
        s.rows == t.rows,
    ensures
        up_step(s, name, r, act, cs, args) == up_step(t, name, r, act, cs, args),
{
    hide(bind_vals);
    hide(bind_cond);
    hide(bind_cols);
    hide(taken);
    hide(insert_all);
    hide(collect);
    hide(alike_schemas);
    if taken(s.schema, s.rows, r) {
        lemma_blind_clash(s.schema, t.schema, s.rows, r);
    }
    if taken(t.schema, s.rows, r) {
        assert(alike_schemas(t.schema, s.schema)) by {
            reveal(alike_schemas);
        }
        lemma_blind_clash(t.schema, s.schema, s.rows, r);
    }
    lemma_blind_insert_key(s.schema, t.schema, s.rows, r);
    assert(s.schema.cols == t.schema.cols && s.schema.checks == t.schema.checks) by {
        reveal(alike_schemas);
    }
    assert(check_new(s.schema, r) == check_new(t.schema, r));
    if let SOnAct::Update { sets, wher } = act {
        if let Some(cs) = cs {
            let x = beside(args, s.schema, r);
            assert(bind_update(s, name, sets, wher, x) == bind_update(t, name, sets, wher, x));
            if let Ok((w, out)) = bind_update(s, name, sets, wher, x) {
                let pred = RExpr::Bin(BinOp::And, Box::new(agrees(cs, r)), Box::new(w));
                if let Ok(new) = collect(SStage { pred, out, cap: None }, s.rows) {
                    lemma_blind_insert_all(s.schema, t.schema, s.rows.filter(|r: SRow| !is_hit(pred, r)), new);
                }
            }
        }
    }
}

proof fn lemma_blind_up_all(s: STable, t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    requires
        alike_schemas(s.schema, t.schema),
        s.rows == t.rows,
    ensures
        up_all(s, name, new, act, cs, args) == up_all(t, name, new, act, cs, args),
    decreases new.len(),
{
    hide(alike_schemas);
    hide(up_step);
    reveal(up_all);
    if new.len() > 0 {
        lemma_blind_up_step(s, t, name, new[0], act, cs, args);
        if let Ok((rs, _)) = up_step(s, name, new[0], act, cs, args) {
            lemma_blind_up_all(
                STable { schema: s.schema, rows: rs },
                STable { schema: t.schema, rows: rs },
                name,
                new.skip(1),
                act,
                cs,
                args,
            );
        }
    }
}

proof fn lemma_blind_upsert(src: SStmt, on: SOn, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike_ends(out_count(upsert_sem(src, on, args, a)), out_count(upsert_sem(src, on, args, b))),
{
    hide(plan_select);
    reveal(proposed);
    reveal(upsert_sem);
    let n = into_table(src);
    assert(a.dom().contains(n) <==> b.dom().contains(n));
    if a.dom().contains(n) {
        lemma_blind_bind_on(a[n], b[n], n, on, args);
        if let SStmt::InsertSelect { table, cols, q } = src {
            lemma_blind_plan_select(a[n].schema, b[n].schema, table, cols, q, args, a, b);
        }
        if let Ok(cs) = bind_on(a[n], n, on, args) {
            if let Ok(new) = proposed(src, args, a) {
                lemma_blind_up_all(a[n], b[n], n, new, on.act, cs, args);
            }
        }
    }
}

/// What is UNIQUE without the column `p`.
proof fn lemma_less_uniq(idx: Seq<SIndex>, p: int, cs: Seq<usize>)
    ensures
        uniq_on(less_idx(idx, p), cs) <==> exists|ds: Seq<usize>| #[trigger] uniq_on(idx, ds) && !ds.contains(p as usize) && less_col(ds, p) == cs,
    decreases idx.len(),
{
    let l = less_idx(idx, p);
    if idx.len() > 0 {
        let d = idx.drop_last();
        let x = idx.last();
        let m = less_idx(d, p);
        lemma_less_uniq(d, p, cs);
        if uniq_on(l, cs) {
            let k = choose|k: int| 0 <= k < l.len() && (#[trigger] l[k]).uniq && l[k].cols == cs;
            if k < m.len() {
                assert(m[k] == l[k]);
                let ds = choose|ds: Seq<usize>| #[trigger] uniq_on(d, ds) && !ds.contains(p as usize) && less_col(ds, p) == cs;
                let j = choose|j: int| 0 <= j < d.len() && (#[trigger] d[j]).uniq && d[j].cols == ds;
                assert(idx[j] == d[j]);
                assert(uniq_on(idx, ds));
            } else {
                assert(idx[idx.len() - 1] == x);
                assert(uniq_on(idx, x.cols));
            }
        }
        if exists|ds: Seq<usize>| #[trigger] uniq_on(idx, ds) && !ds.contains(p as usize) && less_col(ds, p) == cs {
            let ds = choose|ds: Seq<usize>| #[trigger] uniq_on(idx, ds) && !ds.contains(p as usize) && less_col(ds, p) == cs;
            let j = choose|j: int| 0 <= j < idx.len() && (#[trigger] idx[j]).uniq && idx[j].cols == ds;
            if j < d.len() {
                assert(d[j] == idx[j]);
                assert(uniq_on(d, ds));
                let k = choose|k: int| 0 <= k < m.len() && (#[trigger] m[k]).uniq && m[k].cols == cs;
                assert(l[k] == m[k]);
            } else {
                assert(l[l.len() - 1].cols == cs);
            }
        }
    }
}

proof fn lemma_less_alike(x: Seq<SIndex>, y: Seq<SIndex>, p: int)
    requires
        forall|cs: Seq<usize>| #[trigger] uniq_on(x, cs) <==> uniq_on(y, cs),
    ensures
        forall|cs: Seq<usize>| #[trigger] uniq_on(less_idx(x, p), cs) ==> uniq_on(less_idx(y, p), cs),
{
    assert forall|cs: Seq<usize>| #[trigger] uniq_on(less_idx(x, p), cs) implies uniq_on(less_idx(y, p), cs) by {
        lemma_less_uniq(x, p, cs);
        lemma_less_uniq(y, p, cs);
        let ds = choose|ds: Seq<usize>| #[trigger] uniq_on(x, ds) && !ds.contains(p as usize) && less_col(ds, p) == cs;
        assert(uniq_on(y, ds));
    }
}

proof fn lemma_blind_add(table: Name, word: bool, col: SColDef, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike_ends(sem_one(SStmt::AddColumn { table, word, col }, args, a), sem_one(SStmt::AddColumn { table, word, col }, args, b)),
{
    hide(sem_one);
    hide(new_col);
    lemma_sem_alter(table, word, col, args, a);
    lemma_sem_alter(table, word, col, args, b);
    assert(a.dom().contains(table) <==> b.dom().contains(table));
}

proof fn lemma_blind_alter(table: Name, act: SAlter, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike_ends(sem_one(SStmt::Alter { table, act }, args, a), sem_one(SStmt::Alter { table, act }, args, b)),
{
    hide(sem_one);
    hide(alike);
    lemma_sem_reshape(table, act, args, a);
    lemma_sem_reshape(table, act, args, b);
    lemma_blind_reshape(table, act, a, b);
}

#[verifier::spinoff_prover]
proof fn lemma_blind_reshape(table: Name, act: SAlter, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike_ends(out_done(alter_sem(table, act, a)), out_done(alter_sem(table, act, b))),
{
    hide(less_idx);
    hide(uniq_on);
    reveal(alter_sem);
    assert(a.dom().contains(table) <==> b.dom().contains(table));
    match act {
        SAlter::RenameTable(n) => {
            assert(a.dom().contains(n) <==> b.dom().contains(n));
        },
        SAlter::DropColumn { word, col } => if a.dom().contains(table) {
            let p = col_pos(a[table].schema.cols, col);
            let (x, y) = (a[table].schema.idx, b[table].schema.idx);
            lemma_less_alike(x, y, p);
            lemma_less_alike(y, x, p);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_one(q: SStmt, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        !(q is CreateIndex),
        !(q is DropIndex),
    ensures
        alike_ends(sem_one(q, args, a), sem_one(q, args, b)),
{
    hide(sem_one);
    hide(bind_cond);
    hide(comp_rows);
    hide(make_schema);
    hide(plan_insert);
    hide(plan_select);
    hide(insert_all);
    hide(bind_update);
    hide(bind_select);
    hide(run_query);
    match q {
        SStmt::Create { name, cols, cons } => {
            lemma_sem_create(name, cols, cons, args, a);
            lemma_sem_create(name, cols, cons, args, b);
        },
        SStmt::Drop { name } => {
            lemma_sem_drop(name, args, a);
            lemma_sem_drop(name, args, b);
        },
        SStmt::Insert { table, cols, rows } => {
            lemma_sem_insert(table, cols, rows, args, a);
            lemma_sem_insert(table, cols, rows, args, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let (s, t) = (a[table], b[table]);
                assert(plan_insert(s, table, cols, rows, args) == plan_insert(t, table, cols, rows, args)) by {
                    reveal(plan_insert);
                }
                if let Ok(new) = plan_insert(s, table, cols, rows, args) {
                    lemma_blind_insert_all(s.schema, t.schema, s.rows, new);
                }
            }
        },
        SStmt::InsertSelect { table, cols, q } => {
            lemma_sem_insert_select(table, cols, q, args, a);
            lemma_sem_insert_select(table, cols, q, args, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let (s, t) = (a[table], b[table]);
                lemma_blind_plan_select(s.schema, t.schema, table, cols, q, args, a, b);
                if let Ok(new) = plan_select(s.schema, table, cols, q, args, a) {
                    lemma_blind_insert_all(s.schema, t.schema, s.rows, new);
                }
            }
        },
        SStmt::Upsert { src, on } => {
            lemma_sem_upsert(*src, on, args, a);
            lemma_sem_upsert(*src, on, args, b);
            lemma_blind_upsert(*src, on, args, a, b);
        },
        SStmt::Select(s) => {
            lemma_sem_select(s, args, a);
            lemma_sem_select(s, args, b);
            lemma_blind_comp_rows(s, None, args, a, b);
        },
        SStmt::Update { table, sets, wher } => {
            lemma_sem_update(table, sets, wher, args, a);
            lemma_sem_update(table, sets, wher, args, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let (s, t) = (a[table], b[table]);
                assert(bind_update(s, table, sets, wher, args) == bind_update(t, table, sets, wher, args)) by {
                    reveal(bind_update);
                }
                if let Ok((pred, out)) = bind_update(s, table, sets, wher, args) {
                    if let Ok(new) = collect(SStage { pred, out, cap: None }, s.rows) {
                        lemma_blind_insert_all(s.schema, t.schema, crate::change::kept(pred, s.rows), new);
                    }
                }
            }
        },
        SStmt::Delete { table, wher } => {
            lemma_sem_delete(table, wher, args, a);
            lemma_sem_delete(table, wher, args, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
        },
        SStmt::AddColumn { table, word, col } => {
            lemma_blind_add(table, word, col, args, a, b);
        },
        SStmt::Alter { table, act } => {
            lemma_blind_alter(table, act, args, a, b);
        },
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => {
            lemma_sem_txn(args, a);
            lemma_sem_txn(args, b);
        },
        SStmt::With { .. } => {
            reveal(sem_one);
        },
        _ => {},
    }
}

} // verus!
