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
    a.cols == b.cols && a.pk == b.pk && a.checks == b.checks && a.links == b.links && a.kids == b.kids && forall|cs: Seq<usize>| #[trigger] uniq_on(a.idx, cs) <==> uniq_on(b.idx, cs)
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

/// The table of each foreign key is there.
spec fn whole(d: SDb) -> bool {
    forall|n: Name, k: int| #[trigger] link_at(d, n, k) ==> d.dom().contains(d[n].schema.links[k].table)
}

proof fn lemma_blind_refs(a: SDb, b: SDb)
    requires
        alike(a, b),
        whole(a),
        refs_ok(a),
    ensures
        refs_ok(b),
{
    reveal(refs_ok);
    assert forall|n: Name, k: int, i: int| #[trigger] link_at(b, n, k) && 0 <= i < b[n].rows.len() implies has_parent(
        b[n].schema.links[k],
        #[trigger] b[n].rows[i],
        b[b[n].schema.links[k].table],
    ) by {
        assert(a.dom().contains(n));
        assert(link_at(a, n, k));
        let l = a[n].schema.links[k];
        assert(a.dom().contains(l.table));
        assert(has_parent(l, a[n].rows[i], a[l.table]));
        assert(b[l.table].rows == a[l.table].rows && b[l.table].schema.pk == a[l.table].schema.pk);
        assert(has_key(b[l.table].schema, b[l.table].rows, link_key(l, a[n].rows[i])) == has_key(a[l.table].schema, a[l.table].rows, link_key(l, a[n].rows[i])))
            by {
            assert forall|r: SRow| #[trigger] key_of(a[l.table].schema, r) == key_of(b[l.table].schema, r) by {
            }
            lemma_blind_has_key(a[l.table].schema, b[l.table].schema, a[l.table].rows, link_key(l, a[n].rows[i]));
        }
    }
}

proof fn lemma_blind_has_key(a: SSchema, b: SSchema, rs: Seq<SRow>, k: SRow)
    requires
        a.pk == b.pk,
    ensures
        has_key(a, rs, k) == has_key(b, rs, k),
{
    if has_key(a, rs, k) {
        let i = choose|i: int| 0 <= i < rs.len() && key_of(a, #[trigger] rs[i]) == k;
        assert(key_of(b, rs[i]) == k);
    }
    if has_key(b, rs, k) {
        let i = choose|i: int| 0 <= i < rs.len() && key_of(b, #[trigger] rs[i]) == k;
        assert(key_of(a, rs[i]) == k);
    }
}

/// The same rows go by CASCADE.
proof fn lemma_blind_falls(a: SDb, b: SDb, n: Name, r: SRow, k: nat)
    requires
        alike(a, b),
        whole(a),
        a.dom().contains(n),
        falls(a, n, r, k),
    ensures
        falls(b, n, r, k),
    decreases k,
{
    let i = choose|i: int| #[trigger]
        link_at(a, n, i) && {
            let l = a[n].schema.links[i];
            let p = a[l.table];
            &&& l.act is Cascade
            &&& !has_null(link_key(l, r))
            &&& forall|j: int|
                0 <= j < p.rows.len() && key_of(p.schema, #[trigger] p.rows[j]) == link_key(l, r) ==> falls(a, l.table, p.rows[j], (k - 1) as nat)
        };
    let l = a[n].schema.links[i];
    let (p, q) = (a[l.table], b[l.table]);
    assert(a.dom().contains(l.table));
    assert(link_at(b, n, i));
    assert(p.rows == q.rows && p.schema.pk == q.schema.pk);
    assert forall|j: int| 0 <= j < q.rows.len() && key_of(q.schema, #[trigger] q.rows[j]) == link_key(l, r) implies falls(b, l.table, q.rows[j], (k - 1) as nat) by {
        assert(key_of(p.schema, p.rows[j]) == link_key(l, r));
        lemma_blind_falls(a, b, l.table, p.rows[j], (k - 1) as nat);
    }
}

proof fn lemma_alike_back(a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike(b, a),
        whole(a) ==> whole(b),
{
    assert forall|m: Name| #[trigger] b.dom().contains(m) implies b[m].rows == a[m].rows && alike_schemas(b[m].schema, a[m].schema) by {
        assert(a.dom().contains(m));
    }
    if whole(a) {
        assert forall|m: Name, k: int| #[trigger] link_at(b, m, k) implies b.dom().contains(b[m].schema.links[k].table) by {
            assert(a.dom().contains(m));
            assert(link_at(a, m, k));
        }
    }
}

proof fn lemma_blind_cut(a: SDb, b: SDb)
    requires
        alike(a, b),
        whole(a),
    ensures
        alike(cut_down(a), cut_down(b)),
        whole(cut_down(a)),
{
    hide(falls);
    reveal(cut_down);
    let (c, d) = (cut_down(a), cut_down(b));
    lemma_alike_back(a, b);
    assert forall|n: Name| #[trigger] c.dom().contains(n) implies c[n].rows == d[n].rows && alike_schemas(c[n].schema, d[n].schema) by {
        assert(a.dom().contains(n));
        let f = |r: SRow| !doomed(a, n, r);
        let g = |r: SRow| !doomed(b, n, r);
        assert forall|i: int| 0 <= i < a[n].rows.len() implies f(#[trigger] a[n].rows[i]) == g(a[n].rows[i]) by {
            let r = a[n].rows[i];
            if doomed(a, n, r) {
                let k = choose|k: nat| #[trigger] falls(a, n, r, k);
                lemma_blind_falls(a, b, n, r, k);
            }
            if doomed(b, n, r) {
                let k = choose|k: nat| #[trigger] falls(b, n, r, k);
                lemma_blind_falls(b, a, n, r, k);
            }
        }
        crate::fall::lemma_filter_same(a[n].rows, f, g);
    }
    assert(whole(c)) by {
        assert forall|m: Name, k: int| #[trigger] link_at(c, m, k) implies c.dom().contains(c[m].schema.links[k].table) by {
            assert(link_at(a, m, k));
        }
    }
}

/// The check at the end of a statement.
proof fn lemma_blind_ok(x: Res<(SDb, nat)>, y: Res<(SDb, nat)>)
    requires
        alike_ends(out_count(x), out_count(y)),
        x matches Ok(v) ==> whole(v.0),
    ensures
        alike_ends(out_count(checked(x)), out_count(checked(y))),
{
    if let Ok(v) = x {
        let w = y->Ok_0;
        lemma_alike_back(v.0, w.0);
        if refs_ok(v.0) {
            lemma_blind_refs(v.0, w.0);
        }
        if refs_ok(w.0) {
            lemma_blind_refs(w.0, v.0);
        }
    }
}

/// The end of a DELETE of rows of `n`.
#[verifier::spinoff_prover]
proof fn lemma_blind_settled(x: Res<(SDb, nat)>, y: Res<(SDb, nat)>, a: SDb, b: SDb, n: Name)
    requires
        alike(a, b),
        tied(a),
        a.dom().contains(n),
        alike_ends(out_count(x), out_count(y)),
        x matches Ok(v) ==> exists|rs: Seq<SRow>| v.0 == #[trigger] with_rows(a, n, rs),
    ensures
        alike_ends(out_count(settled(x)), out_count(settled(y))),
{
    if let (Ok(v), Ok(w)) = (x, y) {
        let rs = choose|rs: Seq<SRow>| v.0 == #[trigger] with_rows(a, n, rs);
        lemma_whole_rows(a, n, rs);
        lemma_blind_cut(v.0, w.0);
        lemma_blind_ok(Ok((cut_down(v.0), v.1)), Ok((cut_down(w.0), w.1)));
    }
}

proof fn lemma_whole_rows(a: SDb, n: Name, rs: Seq<SRow>)
    requires
        tied(a),
        a.dom().contains(n),
    ensures
        whole(with_rows(a, n, rs)),
{
    reveal(tied);
    let v = with_rows(a, n, rs);
    assert forall|m: Name, k: int| #[trigger] link_at(v, m, k) implies v.dom().contains(v[m].schema.links[k].table) by {
        assert(link_at(a, m, k));
    }
}

/// The check at the end of a statement on the rows of `n`.
#[verifier::spinoff_prover]
proof fn lemma_blind_checked(x: Res<(SDb, nat)>, y: Res<(SDb, nat)>, a: SDb, b: SDb, n: Name)
    requires
        alike(a, b),
        tied(a),
        a.dom().contains(n),
        alike_ends(out_count(x), out_count(y)),
        x matches Ok(v) ==> exists|rs: Seq<SRow>| v.0 == #[trigger] with_rows(a, n, rs),
    ensures
        alike_ends(out_count(checked(x)), out_count(checked(y))),
{
    if let Ok(v) = x {
        let rs = choose|rs: Seq<SRow>| v.0 == #[trigger] with_rows(a, n, rs);
        lemma_whole_rows(a, n, rs);
    }
    lemma_blind_ok(x, y);
}

proof fn lemma_alike_insert(a: SDb, b: SDb, n: Name, t: STable)
    requires
        alike(a, b),
    ensures
        alike(a.insert(n, t), b.insert(n, t)),
{
    hide(uniq_on);
    let (c, d) = (a.insert(n, t), b.insert(n, t));
    assert forall|x: Name| #[trigger] c.dom().contains(x) <==> d.dom().contains(x) by {
        assert(a.dom().contains(x) <==> b.dom().contains(x));
    }
    assert forall|x: Name| #[trigger] c.dom().contains(x) implies c[x].rows == d[x].rows && alike_schemas(c[x].schema, d[x].schema) by {
        if x != n {
            assert(a.dom().contains(x));
        }
    }
}

proof fn lemma_alike_remove(a: SDb, b: SDb, n: Name)
    requires
        alike(a, b),
    ensures
        alike(a.remove(n), b.remove(n)),
{
    hide(uniq_on);
    let (c, d) = (a.remove(n), b.remove(n));
    assert forall|x: Name| #[trigger] c.dom().contains(x) <==> d.dom().contains(x) by {
        assert(a.dom().contains(x) <==> b.dom().contains(x));
    }
    assert forall|x: Name| #[trigger] c.dom().contains(x) implies c[x].rows == d[x].rows && alike_schemas(c[x].schema, d[x].schema) by {
        assert(a.dom().contains(x));
    }
}

/// CREATE TABLE binds its foreign keys alike.
#[verifier::spinoff_prover]
proof fn lemma_blind_links(sc: SSchema, name: Name, fs: Seq<(Seq<Name>, SFk)>, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        add_links(sc, name, fs, a) == add_links(sc, name, fs, b),
        add_links(sc, name, fs, a) matches Ok(s) ==> forall|k: int|
            sc.links.len() <= k < s.links.len() ==> (#[trigger] s.links[k]).table == name || a.dom().contains(s.links[k].table),
        add_links(sc, name, fs, a) matches Ok(s) ==> s.links.len() >= sc.links.len(),
    decreases fs.len(),
{
    hide(bind_cols);
    hide(same_cols);
    if fs.len() > 0 {
        lemma_blind_links(sc, name, fs.drop_last(), a, b);
        let f = fs.last().1;
        assert(a.dom().contains(f.table) <==> b.dom().contains(f.table));
        assert(make_link(sc, name, fs.last().0, f, a) == make_link(sc, name, fs.last().0, f, b));
        assert(make_link(sc, name, fs.last().0, f, a) matches Ok(l) ==> l.table == f.table);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_adopted(ls: Seq<SLink>, n: Name, a: SDb, b: SDb, add: bool)
    requires
        alike(a, b),
        forall|k: int| 0 <= k < ls.len() ==> a.dom().contains((#[trigger] ls[k]).table),
    ensures
        alike(if add { adopted(a, ls, n) } else { disowned(a, ls, n) }, if add { adopted(b, ls, n) } else { disowned(b, ls, n) }),
        (if add { adopted(a, ls, n) } else { disowned(a, ls, n) }).dom() == a.dom(),
    decreases ls.len(),
{
    hide(uniq_on);
    if ls.len() > 0 {
        let t = ls.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies a.dom().contains((#[trigger] t[k]).table) by {
            assert(t[k] == ls[k]);
        }
        lemma_blind_adopted(t, n, a, b, add);
        let (c, d) = (if add { adopted(a, t, n) } else { disowned(a, t, n) }, if add { adopted(b, t, n) } else { disowned(b, t, n) });
        let p = ls[ls.len() - 1].table;
        assert(c.dom().contains(p));
        assert(alike(c, d));
        assert(d.dom().contains(p));
        let e = if add { adopted(a, ls, n) } else { disowned(a, ls, n) };
        assert(e.dom() =~= c.dom());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_create(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
    ensures
        alike_ends(sem_one(SStmt::Create { name, cols, cons }, args, a), sem_one(SStmt::Create { name, cols, cons }, args, b)),
{
    hide(sem_one);
    hide(alike_schemas);
    hide(adopted);
    hide(disowned);
    hide(add_links);
    hide(make_schema);
    lemma_sem_create(name, cols, cons, args, a);
    lemma_sem_create(name, cols, cons, args, b);
    assert(a.dom().contains(name) <==> b.dom().contains(name));
    if let Ok(sc) = make_schema(cols, cons) {
        let fs = col_fks(cols) + tab_fks(cons);
        crate::stay::lemma_no_links(cols, cons);
        lemma_blind_links(sc, name, fs, a, b);
        if let Ok(s) = add_links(sc, name, fs, a) {
            let t = STable { schema: s, rows: Seq::empty() };
            lemma_alike_insert(a, b, name, t);
            lemma_blind_adopted(s.links, name, a.insert(name, t), b.insert(name, t), true);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_drop(name: Name, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        tied(a),
    ensures
        alike_ends(sem_one(SStmt::Drop { name }, args, a), sem_one(SStmt::Drop { name }, args, b)),
{
    hide(sem_one);
    hide(adopted);
    hide(disowned);
    lemma_sem_drop(name, args, a);
    lemma_sem_drop(name, args, b);
    assert(a.dom().contains(name) <==> b.dom().contains(name));
    if a.dom().contains(name) {
        let ls = a[name].schema.links;
        assert forall|k: int| 0 <= k < ls.len() implies a.dom().contains((#[trigger] ls[k]).table) by {
            reveal(tied);
            assert(link_at(a, name, k));
        }
        assert(alike_schemas(a[name].schema, b[name].schema));
        lemma_blind_adopted(ls, name, a, b, false);
        lemma_alike_remove(disowned(a, ls, name), disowned(b, ls, name), name);
    }
}

/// The rows that a statement changes.
proof fn lemma_blind_touched(q: SStmt, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        gives_back(q),
        a.dom().contains(changed_table(q)),
    ensures
        touched(q, args, a) == touched(q, args, b),
        b.dom().contains(changed_table(q)),
        a[changed_table(q)].schema.cols == b[changed_table(q)].schema.cols,
{
    hide(comp_rows);
    hide(bind_cond);
    hide(bind_comp);
    hide(bind_update);
    reveal(proposed);
    reveal(touched);
    let n = changed_table(q);
    let (s, t) = (a[n], b[n]);
    assert(a.dom().contains(n) <==> b.dom().contains(n));
    match q {
        SStmt::Update { table, sets, wher } => {
            lemma_blind_bind_update(s, t, table, sets, wher, args);
            lemma_blind_changes(table, Some(sets), wher, args, a, b);
        },
        SStmt::Delete { table, wher } => {
            lemma_blind_changes(table, None, wher, args, a, b);
        },
        SStmt::Insert { table, cols, rows } => {
            assert(plan_insert(s, table, cols, rows, args) == plan_insert(t, table, cols, rows, args)) by {
                reveal(plan_insert);
            }
        },
        SStmt::InsertSelect { table, cols, q } => {
            lemma_blind_plan_select(s.schema, t.schema, table, cols, q, args, a, b);
        },
        SStmt::Upsert { src, on } => {
            assert(proposed(*src, args, a) == proposed(*src, args, b)) by {
                reveal(plan_insert);
                if let SStmt::InsertSelect { table, cols, q } = *src {
                    lemma_blind_plan_select(s.schema, t.schema, table, cols, q, args, a, b);
                }
            }
            lemma_blind_bind_on(s, t, n, on, args);
            if let Ok(cs) = bind_on(s, n, on, args) {
                if let Ok(new) = proposed(*src, args, a) {
                    lemma_blind_up_all(s, t, n, new, on.act, cs, args);
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_blind_main(q: SStmt, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        tied(a),
        !(q is CreateIndex),
        !(q is DropIndex),
    ensures
        alike_ends(sem_main(q, args, a), sem_main(q, args, b)),
{
    hide(sem_one);
    if let SStmt::Returning { stmt: main, items } = q {
        reveal(returning_sem);
        assert(a.dom().contains(changed_table(*main)) <==> b.dom().contains(changed_table(*main)));
        if gives_back(*main) && a.dom().contains(changed_table(*main)) {
            lemma_blind_touched(*main, args, a, b);
            lemma_blind_one(*main, args, a, b);
        }
    } else {
        lemma_blind_one(q, args, a, b);
    }
}

/// Of a database whose foreign keys hold: indexes that are not UNIQUE cannot be told from what statements do.
pub proof fn lemma_indexes_do_not_show(q: SStmt, params: Seq<SVal>, a: SDb, b: SDb)
    requires
        alike(a, b),
        tied(a),
        !(q is CreateIndex),
        !(q is DropIndex),
        q matches SStmt::With { main, .. } ==> !(*main is CreateIndex) && !(*main is DropIndex),
        q matches SStmt::IfNeeded { stmt: main } ==> !(*main is CreateIndex) && !(*main is DropIndex),
    ensures
        alike_ends(sem(q, params, a), sem(q, params, b)),
{
    hide(sem_one);
    if let SStmt::With { subs, main } = q {
        lemma_blind_subs(subs, params, a, b);
        if let Ok(v) = known_subs(subs, params, a) {
            lemma_blind_main(*main, top_args(params, v), a, b);
        }
    } else if let SStmt::IfNeeded { stmt: main } = q {
        lemma_blind_one(*main, no_subs(params), a, b);
    } else {
        lemma_blind_main(q, no_subs(params), a, b);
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
    reveal(check_source);
    reveal(plan_select);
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

proof fn lemma_blind_bind_change(s: STable, t: STable, name: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, cols: Seq<Hidden>)
    requires
        s.schema.cols == t.schema.cols,
    ensures
        bind_change(s, name, sets, wher, args, cols) == bind_change(t, name, sets, wher, args, cols),
{
    hide(bind_cols);
    hide(bind_vals);
    hide(bind_cond);
}

/// The rows that an UPDATE or DELETE with a subquery that waits changes.
proof fn lemma_blind_changes(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        a.dom().contains(n),
    ensures
        each_changes(a[n], n, sets, wher, args, a) == each_changes(b[n], n, sets, wher, args, b),
{
    hide(hidden_cols);
    hide(bind_change);
    hide(each_rows);
    hide(first_rows);
    hide(run_query);
    hide(widen);
    hide(after_widen);
    hide(before);
    reveal(each_changes);
    reveal(each_bound);
    reveal(change_query);
    let (s, t) = (a[n], b[n]);
    assert(s.schema.cols == t.schema.cols);
    let sc = scope_of(n, s.schema.cols);
    lemma_blind_hidden(args.subs, args.params, args.outer.push(level(sc, nulls(sc.len()))), sc.len(), a, b);
    if let Ok(cols) = hidden_cols(args.subs, args.params, args.outer.push(level(sc, nulls(sc.len()))), sc.len(), a) {
        let xs = match sets {
            Some(s) => s,
            None => Seq::empty(),
        };
        lemma_blind_bind_change(s, t, n, xs, wher, args, cols);
    }
    if let Ok((w, out)) = each_bound(s, n, sets, wher, args, a) {
        let q = change_query(n, s.schema.cols.len(), w, out);
        let f = before(q, sc.len());
        assert(f.tables == seq![n] && f.steps.len() == 0) by {
            reveal(before);
        }
        lemma_each_rows(q, sc, args, a);
        lemma_each_rows(q, sc, args, b);
        lemma_blind_run(f, a, b);
        if let Ok(ws) = first_rows(f, a) {
            lemma_blind_widen(ws, args, sc, a, b);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blind_each(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, a: SDb, b: SDb)
    requires
        alike(a, b),
        tied(a),
        any_waits(args.subs),
    ensures
        alike_ends(sem_one(change_stmt(n, sets, wher), args, a), sem_one(change_stmt(n, sets, wher), args, b)),
{
    hide(sem_one);
    hide(insert_all);
    reveal(swapped_rows);
    lemma_sem_each(n, sets, wher, args, a);
    lemma_sem_each(n, sets, wher, args, b);
    assert(a.dom().contains(n) <==> b.dom().contains(n));
    reveal(each_sem);
    if a.dom().contains(n) {
        lemma_blind_changes(n, sets, wher, args, a, b);
        if let Ok((new, gone)) = each_changes(a[n], n, sets, wher, args, a) {
            lemma_blind_insert_all(a[n].schema, b[n].schema, without_rows(a[n].rows, gone), coming(sets, new));
        }
        if sets is Some {
            lemma_blind_checked(each_sem(n, sets, wher, args, a), each_sem(n, sets, wher, args, b), a, b, n);
        } else {
            lemma_blind_settled(each_sem(n, sets, wher, args, a), each_sem(n, sets, wher, args, b), a, b, n);
        }
    }
}

/// Binding an UPDATE looks at the columns only.
proof fn lemma_blind_bind_update(s: STable, t: STable, name: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs)
    requires
        s.schema.cols == t.schema.cols,
    ensures
        bind_update(s, name, sets, wher, args) == bind_update(t, name, sets, wher, args),
{
    hide(bind_cols);
    hide(bind_vals);
    hide(bind_cond);
}

proof fn lemma_blind_bind_on(s: STable, t: STable, name: Name, on: SOn, args: SArgs)
    requires
        alike_schemas(s.schema, t.schema),
    ensures
        bind_on(s, name, on, args) == bind_on(t, name, on, args),
{
    hide(bind_cols);
    hide(bind_update);
    hide(unique_cols);
    if let SOnAct::Update { sets, wher } = on.act {
        let x = beside(args, s.schema, Seq::new(s.schema.cols.len(), |i: int| Val::Null));
        lemma_blind_bind_update(s, t, name, sets, wher, x);
    }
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
        step_wrote(s, name, r, act, cs, args) == step_wrote(t, name, r, act, cs, args),
{
    hide(bind_update);
    hide(check_new);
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
    assert(check_new(s.schema, r) == check_new(t.schema, r)) by {
        reveal(check_new);
    }
    if let SOnAct::Update { sets, wher } = act {
        if let Some(cs) = cs {
            let x = beside(args, s.schema, r);
            lemma_blind_bind_update(s, t, name, sets, wher, x);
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
        up_wrote(s, name, new, act, cs, args) == up_wrote(t, name, new, act, cs, args),
    decreases new.len(),
{
    hide(alike_schemas);
    hide(up_step);
    hide(step_wrote);
    reveal(up_all);
    reveal(up_wrote);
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
    reveal(plan_insert);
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
        tied(a),
        !(q is CreateIndex),
        !(q is DropIndex),
    ensures
        alike_ends(sem_one(q, args, a), sem_one(q, args, b)),
{
    hide(sem_one);
    hide(bind_cond);
    hide(comp_rows);
    hide(make_schema);
    hide(insert_all);
    hide(bind_update);
    hide(bind_select);
    hide(run_query);
    match q {
        SStmt::Create { name, cols, cons } => {
            lemma_blind_create(name, cols, cons, args, a, b);
        },
        SStmt::Drop { name } => {
            lemma_blind_drop(name, args, a, b);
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
                    lemma_blind_checked(inserted(a, table, new), inserted(b, table, new), a, b, table);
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
                    lemma_blind_checked(inserted(a, table, new), inserted(b, table, new), a, b, table);
                }
            }
        },
        SStmt::Upsert { src, on } => {
            lemma_sem_upsert(*src, on, args, a);
            lemma_sem_upsert(*src, on, args, b);
            lemma_blind_upsert(*src, on, args, a, b);
            let n = into_table(*src);
            assert(a.dom().contains(n) <==> b.dom().contains(n));
            reveal(upsert_sem);
            if a.dom().contains(n) {
                lemma_blind_checked(upsert_sem(*src, on, args, a), upsert_sem(*src, on, args, b), a, b, n);
            }
        },
        SStmt::Select(s) => {
            lemma_sem_select(s, args, a);
            lemma_sem_select(s, args, b);
            lemma_blind_comp_rows(s, None, args, a, b);
        },
        SStmt::Update { table, sets, wher } => {
            if any_waits(args.subs) {
                lemma_blind_each(table, Some(sets), wher, args, a, b);
                return;
            }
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
                    lemma_blind_checked(crate::cost::updated(a, table, pred, out), crate::cost::updated(b, table, pred, out), a, b, table);
                }
            }
        },
        SStmt::Delete { table, wher } => {
            if any_waits(args.subs) {
                lemma_blind_each(table, None, wher, args, a, b);
                return;
            }
            lemma_sem_delete(table, wher, args, a);
            lemma_sem_delete(table, wher, args, b);
            assert(a.dom().contains(table) <==> b.dom().contains(table));
            if a.dom().contains(table) {
                let cx = Cx { scope: scope_of(table, a[table].schema.cols), args, group: None, cols: Seq::empty() };
                if let Ok(w) = bind_cond(wher, cx, Seq::empty()) {
                    lemma_blind_settled(crate::cost::deleted(a, table, w.e), crate::cost::deleted(b, table, w.e), a, b, table);
                }
            }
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
        SStmt::With { .. } | SStmt::IfNeeded { .. } | SStmt::Returning { .. } => {
            reveal(sem_one);
        },
        _ => {},
    }
}

} // verus!
