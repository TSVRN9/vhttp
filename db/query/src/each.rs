//! `UPDATE` and `DELETE` with a subquery that is run for each row, proved equal to `sub::each_sem`. The rows are found as a SELECT finds
//! them, with the new row and the old one side by side; what is left to show is that the old ones are rows of the table, in its order.
use crate::ast::*;
use crate::bind::*;
#[cfg(verus_only)]
use crate::cases::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::dml::*;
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
use crate::refs::*;
use crate::reshape::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::stage::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::fall::SGone;
use crate::sweep::settle_gone;
#[cfg(verus_only)]
use crate::toll::leave_cost;
#[cfg(verus_only)]
use crate::sub::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

pub open spec fn as_wide(rs: Seq<SRow>, n: nat) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() == n
}

/// Each row is one of `out` for a row of `rs`, and behind it the first `n` columns of that.
pub open spec fn beside_own(b: Seq<SRow>, out: Seq<SRExpr>, n: nat) -> bool {
    &&& as_wide(b, out.len() + n)
    &&& forall|i: int, c: usize|
        0 <= i < b.len() && c < n && c < out.len() && out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) ==> #[trigger] b[i][c as int] == b[i][out.len() + c]
}

/// A pass that gives the first `n` columns behind `out` gives those of some of its rows, in order.
proof fn lemma_pass_own(pred: SRExpr, out: Seq<SRExpr>, n: nat, rs: Seq<SRow>)
    requires
        n <= usize::MAX,
        forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() >= n,
    ensures
        collect(SStage { pred, out: out + own_cols(n), cap: None }, rs) matches Ok(b) ==> beside_own(b, out, n) && within(tails(b, out.len()), heads(rs, n)),
    decreases rs.len(),
{
    hide(eval_all);
    hide(crate::sem::holds);
    let q = SStage { pred, out: out + own_cols(n), cap: None };
    if rs.len() > 0 {
        let d = rs.drop_last();
        let l = rs.last();
        assert(l == rs[rs.len() - 1]);
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() >= n by {
            assert(d[i] == rs[i]);
        }
        lemma_pass_own(pred, out, n, d);
        lemma_steps_last(q, Ok(Seq::empty()), rs);
        assert(heads(rs, n).drop_last() =~= heads(d, n));
        if let Ok(b) = collect(q, rs) {
            let a = collect(q, d)->Ok_0;
            if crate::sem::holds(pred, l) == Ok::<bool, SqlErr>(true) {
                lemma_eval_own(out, l, n);
                let o = eval_all(out, l)->Ok_0;
                lemma_eval_all_len(out, l);
                let x = o + l.take(n as int);
                assert(b == a.push(x));
                assert(x.skip(out.len() as int) =~= l.take(n as int));
                assert(tails(b, out.len()).drop_last() =~= tails(a, out.len()));
                assert(tails(b, out.len()).last() == heads(rs, n).last());
                assert forall|i: int, c: usize|
                    0 <= i < b.len() && c < n && c < out.len() && out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) implies #[trigger] b[i][c as int] == b[i][out.len() + c] by {
                    if i < a.len() {
                        assert(b[i] == a[i]);
                        assert(a[i][c as int] == a[i][out.len() + c]);
                    } else {
                        lemma_eval_all_at(out, l, c as int);
                    }
                }
            } else {
                assert(b == a);
            }
        }
    } else {
        assert(collect(q, rs) == Ok::<Seq<SRow>, SqlErr>(Seq::empty()));
    }
}

/// The rows with their hidden columns begin as they did.
proof fn lemma_widen_heads(ws: Seq<SRow>, args: SArgs, sc: Scope, db: SDb, n: nat)
    requires
        as_wide(ws, n),
    ensures
        widen(ws, args, sc, db) matches Ok(src) ==> heads(src, n) == ws && forall|i: int| 0 <= i < src.len() ==> (#[trigger] src[i]).len() >= n,
    decreases ws.len(),
{
    hide(sub_vals);
    if ws.len() > 0 {
        let d = ws.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n by {
            assert(d[i] == ws[i]);
        }
        lemma_widen_heads(d, args, sc, db, n);
        if let Ok(src) = widen(ws, args, sc, db) {
            let a = widen(d, args, sc, db)->Ok_0;
            let l = ws.last();
            assert(ws[ws.len() - 1].len() == n);
            assert(src.last().take(n as int) =~= l);
            assert(heads(src, n) =~= heads(a, n).push(l));
            assert(ws =~= d.push(l));
        }
    } else if let Ok(src) = widen(ws, args, sc, db) {
        assert(heads(src, n) =~= ws);
    }
}

proof fn lemma_plain_end(q: SQuery, rs: Seq<SRow>)
    requires
        q.group is None,
        !q.distinct,
        q.desc.len() == 0,
        q.win == (SWindow { skip: 0, take: None }),
    ensures
        end_query(rs, q) == Ok::<Seq<SRow>, SqlErr>(rs),
{
    lemma_sort_no_key(rs, q.desc);
    assert(rs.skip(0) =~= rs);
    if rs.len() == 0 {
        assert(rs =~= Seq::empty());
    }
    assert(rs.map_values(|r: SRow| r.skip(0)) =~= rs) by {
        assert forall|i: int| 0 <= i < rs.len() implies #[trigger] rs[i].skip(0) == rs[i] by {
            assert(rs[i].skip(0) =~= rs[i]);
        }
    }
}

/// The rows for which the subqueries are run.
proof fn lemma_change_first(q: SQuery, name: Name, n: nat, db: SDb)
    requires
        n <= usize::MAX,
        as_wide(db[name].rows, n),
        q.tables == seq![name],
        q.steps.len() == 0,
        q.win.take is None,
    ensures
        first_rows(before(q, n), db) matches Ok(ws) ==> as_wide(ws, n) && within(ws, db[name].rows),
{
    hide(collect);
    let rs = db[name].rows;
    let f = before(q, n);
    if let Ok(ws) = first_rows(f, db) {
        assert(f.tables.map_values(|n: Name| db[n].rows) =~= seq![rs]);
        lemma_cross_one(rs);
        assert(Seq::<SRExpr>::empty() + own_cols(n) =~= own_cols(n));
        lemma_pass_own(f.pred, Seq::empty(), n, rs);
        assert(heads(rs, n) =~= rs) by {
            assert forall|i: int| 0 <= i < rs.len() implies #[trigger] rs[i].take(n as int) == rs[i] by {
                assert(rs[i].take(n as int) =~= rs[i]);
            }
        }
        assert(tails(ws, 0) =~= ws) by {
            assert forall|i: int| 0 <= i < ws.len() implies #[trigger] ws[i].skip(0) == ws[i] by {
                assert(ws[i].skip(0) =~= ws[i]);
            }
        }
    }
}

/// The rows that the SELECT for an UPDATE or DELETE gives: behind the new ones the old, which are rows of the table in its order.
#[verifier::spinoff_prover]
pub proof fn lemma_change_rows(name: Name, n: nat, w: SRExpr, out: Seq<SRExpr>, sc: Scope, args: SArgs, db: SDb)
    requires
        n <= usize::MAX,
        sc.len() == n,
        as_wide(db[name].rows, n),
    ensures
        each_rows(change_query(name, n, w, out), sc, args, db) matches Ok(b) ==> beside_own(b, out, n) && within(tails(b, out.len()), db[name].rows),
{
    hide(collect);
    hide(end_query);
    hide(each_rows);
    hide(widen);
    hide(first_rows);
    hide(before);
    hide(beside_own);
    hide(within);
    reveal(change_query);
    let q = change_query(name, n, w, out);
    lemma_each_rows(q, sc, args, db);
    lemma_change_first(q, name, n, db);
    if let Ok(ws) = first_rows(before(q, n), db) {
        lemma_widen_heads(ws, args, sc, db, n);
        if let Ok(src) = widen(ws, args, sc, db) {
            lemma_pass_own(w, out, n, src);
            if let Ok(b) = collect(first_stage(q), src) {
                lemma_plain_end(q, b);
                lemma_within_trans(tails(b, out.len()), ws, db[name].rows);
            }
        }
    }
}

// ---- running ----

pub open spec fn osets(s: Option<&Vec<SetItem>>) -> Option<Seq<SSetItem>> {
    match s {
        Some(s) => Some(setsv(s@)),
        None => None,
    }
}

/// What it costs to know the rows that change (`sub::each_ends` begins with it).
#[verifier::opaque]
pub open spec fn found_cost(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Cost {
    let sc = scope_of(name, t.schema.cols);
    after(
        wait_reads(args.subs),
        match each_bound(t, name, sets, wher, args, db) {
            Err(_) => free_of_charge(),
            Ok((w, out)) => each_cost(change_query(name, sc.len(), w, out), sc, args, db),
        },
    )
}

/// `look`: the new rows may have other keys.
#[verifier::opaque]
pub open spec fn looks(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> bool {
    match each_bound(t, name, sets, wher, args, db) {
        Err(_) => true,
        Ok((w, out)) => !(sets is Some && keeps_key(t.schema, out)),
    }
}

/// What an UPDATE makes of a row.
#[verifier::opaque]
pub open spec fn outs(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Seq<SRExpr> {
    match each_bound(t, name, sets, wher, args, db) {
        Err(_) => Seq::empty(),
        Ok((w, out)) => out,
    }
}

/// The rows of an UPDATE or DELETE: what comes in, and what goes.
#[verifier::opaque]
pub open spec fn swap_ok(t: STable, new: Seq<SRow>, gone: Seq<SRow>, out: Seq<SRExpr>, update: bool, look: bool) -> bool {
    &&& update ==> out.len() == t.schema.cols.len() && all_made(out, gone, new)
    &&& new.len() == gone.len()
    &&& as_wide(new, if update { t.schema.cols.len() } else { 0 })
    &&& as_wide(gone, t.schema.cols.len())
    &&& within(gone, t.rows)
    &&& !update ==> look
    &&& !look ==> forall|i: int| 0 <= i < new.len() ==> key_of(t.schema, #[trigger] new[i]) == key_of(t.schema, gone[i])
}

proof fn lemma_table_wide(t: STable)
    requires
        table_wf(t),
    ensures
        as_wide(t.rows, t.schema.cols.len()),
{
    assert forall|i: int| 0 <= i < t.rows.len() implies (#[trigger] t.rows[i]).len() == t.schema.cols.len() by {
        assert(row_ok(t.schema, t.rows[i]));
    }
}

proof fn lemma_swap_ok(t: STable, name: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        t == db[name],
        table_wf(t),
        schema_wf(t.schema),
    ensures
        each_changes(t, name, sets, wher, args, db) matches Ok((new, gone)) ==> swap_ok(
            t,
            new,
            gone,
            outs(t, name, sets, wher, args, db),
            sets is Some,
            looks(t, name, sets, wher, args, db),
        ),
{
    hide(each_rows);
    hide(bind_cols);
    hide(bind_vals);
    hide(bind_cond);
    hide(hidden_cols);
    hide(within);
    reveal(each_changes);
    reveal(each_bound);
    reveal(outs);
    reveal(looks);
    reveal(swap_ok);
    let sc = scope_of(name, t.schema.cols);
    let n = t.schema.cols.len();
    if let Ok((w, out)) = each_bound(t, name, sets, wher, args, db) {
        lemma_table_wide(t);
        lemma_change_rows(name, n, w, out, sc, args, db);
        if let Ok(b) = each_rows(change_query(name, n, w, out), sc, args, db) {
            let (new, gone) = (heads(b, out.len()), tails(b, out.len()));
            if sets is Some {
                assert forall|i: int| 0 <= i < new.len() implies made(out, gone[i], #[trigger] new[i]) by {
                    assert forall|c: usize| c < out.len() && #[trigger] out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c) implies new[i][c as int] == gone[i][c as int] by {
                        assert(b[i][c as int] == b[i][out.len() + c]);
                    }
                }
            }
            if sets is Some && keeps_key(t.schema, out) {
                assert forall|i: int| 0 <= i < new.len() implies key_of(t.schema, #[trigger] new[i]) == key_of(t.schema, gone[i]) by {
                    assert forall|k: int| 0 <= k < t.schema.pk.len() implies new[i][#[trigger] t.schema.pk[k] as int] == gone[i][t.schema.pk[k] as int] by {
                        let c = t.schema.pk[k];
                        assert(c < n);
                        assert(out[c as int] == RExpr::<Seq<u8>, Seq<SVal>>::Col(c));
                        assert(b[i][c as int] == b[i][out.len() + c]);
                    }
                    assert(key_of(t.schema, new[i]) =~= key_of(t.schema, gone[i]));
                }
            }
        }
    }
}

fn push_own(out: &mut Vec<XExpr>, n: usize)
    ensures
        rvs(final(out)@) == rvs(old(out)@) + own_cols(n as nat),
{
    let ghost out0 = rvs(out@);
    let mut i = 0;
    assert(out0 + own_cols(0) =~= out0);
    while i < n
        invariant
            i <= n,
            rvs(out@) == out0 + own_cols(i as nat),
        decreases n - i,
    {
        let ghost prev = out@;
        out.push(RExpr::Col(i));
        assert(rvs(out@) =~= rvs(prev).push(RExpr::Col(i)));
        assert(out0 + own_cols((i + 1) as nat) =~= (out0 + own_cols(i as nat)).push(RExpr::Col(i)));
        i += 1;
    }
}

/// The SELECT for the rows, and whether keys may change.
#[verifier::spinoff_prover]
fn each_bound_exec<'a, M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: &Schema,
    sets: Option<&Vec<SetItem>>,
    wher: &Option<PExpr>,
    args: Args<'a>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(Query<'a>, usize, Vec<ScopeCol>, bool, bool), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(wait_reads(args@.subs)), 0, true),
        ({
            let t = db[table@];
            let want = each_bound(t, table@, osets(sets), oev(*wher), args@, db);
            match r {
                Ok((b, k, scope, look, still)) => {
                    &&& same_db(*old(m), *final(m), db)
                    &&& want matches Ok((w, out)) && b@ == change_query(table@, sc@.cols.len(), w, out) && k == out.len()
                    &&& scopev(scope@) == scope_of(table@, sc@.cols)
                    &&& look == looks(t, table@, osets(sets), oev(*wher), args@, db)
                    &&& still == (sets is Some && quiet(t.schema, outs(t, table@, osets(sets), oev(*wher), args@, db)))
                    &&& b.desc@.len() == 0
                },
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<(SRExpr, Seq<SRExpr>), SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(bind_change);
    hide(hidden_cols);
    hide(wait_reads);
    hide(schema_wf);
    proof {
        reveal(each_bound);
        reveal(change_query);
        reveal(outs);
        reveal(looks);
    }
    let ghost n = table@;
    let ghost t = db[n];
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, table, &sc.cols);
    assert(scopev(scope@) =~= scope_of(n, sc@.cols));
    let width = sc.cols.len();
    let cols = match hidden_exec(m, args.subs, args.params, args.outer, &scope, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let none: Vec<SetItem> = Vec::new();
    assert(setsv(none@) =~= Seq::empty());
    let (update, items) = match sets {
        Some(s) => (true, s),
        None => (false, &none),
    };
    let (w, out) = match bind_change_exec(sc, table, items, wher, args, Some(&cols), Ghost(t)) {
        Ok(x) => x,
        Err(e) => return Err(DbErr::Sql(e)),
    };
    let look = !update || !keeps_key_exec(sc, &out);
    let still = update && quiet_exec(sc, &out);
    let mut fresh: Vec<XExpr> = Vec::new();
    if update {
        fresh = out;
    }
    let mut out = fresh;
    let k = out.len();
    let ghost out0 = rvs(out@);
    assert(!update ==> out0 =~= Seq::empty());
    push_own(&mut out, width);
    let mut tables: Vec<Vec<u8>> = Vec::new();
    tables.push(copy_bytes(table.as_slice()));
    let b = Query {
        tables,
        base: width,
        on: RExpr::Lit(Val::Bool(true)),
        steps: Vec::new(),
        pred: w,
        group: None,
        having: RExpr::Lit(Val::Bool(true)),
        out,
        desc: Vec::new(),
        tys: Vec::new(),
        names: Vec::new(),
        distinct: false,
        win: Window { skip: 0, take: None },
    };
    let ghost q = change_query(n, width as nat, rv(w), out0);
    assert(b@ == q) by {
        assert(b@.tables =~= q.tables);
        assert(b@.steps =~= q.steps);
        assert(b@.desc =~= q.desc);
        assert(b@.tys =~= q.tys);
        assert(b@.names =~= q.names);
    }
    Ok((b, k, scope, look, still))
}

/// The rows cut after `k` values: they are twice in memory.
#[verifier::spinoff_prover]
fn apart<M: OrderedMap>(m: &mut Meter<M>, both: Pile<Row>, k: usize, n: usize) -> (r: (Pile<Row>, Pile<Row>))
    requires
        as_wide(rows(both@), k as nat + n as nat),
    ensures
        same_map(*old(m), *final(m)),
        grown(old(m).work(), final(m).work(), both@.len() as int),
        r.0@.len() == both@.len(),
        rows(r.0@) == heads(rows(both@), k as nat),
        rows(r.1@) == tails(rows(both@), k as nat),
{
    let ghost bs = rows(both@);
    proof {
        assert forall|i: int| 0 <= i < both@.len() implies (#[trigger] both@[i])@.len() == k + n by {
            assert(bs[i] == vals(both@[i]@));
            assert(bs[i].len() == k + n);
        }
    }
    let Tracked(mut places) = m.take(Ghost(both@.len()));
    let (new, gone) = unzip(both, k, Ghost(n as nat), Tracked(&mut places));
    m.give(Tracked(places));
    proof {
        assert forall|i: int| 0 <= i < bs.len() implies rows(new@)[i] == #[trigger] bs[i].take(k as int) && rows(gone@)[i] == bs[i].skip(k as int) by {
            assert(bs[i] == vals(both@[i]@));
            assert(bs[i] == vals(new@[i]@) + vals(gone@[i]@));
            assert(vals(new@[i]@).len() == k);
            assert(bs[i].take(k as int) =~= vals(new@[i]@));
            assert(bs[i].skip(k as int) =~= vals(gone@[i]@));
        }
        assert(rows(new@) =~= heads(bs, k as nat)) by {
            assert forall|i: int| 0 <= i < bs.len() implies rows(new@)[i] == #[trigger] heads(bs, k as nat)[i] by {
                assert(rows(new@)[i] == bs[i].take(k as int));
            }
        }
        assert(rows(gone@) =~= tails(bs, k as nat)) by {
            assert forall|i: int| 0 <= i < bs.len() implies rows(gone@)[i] == #[trigger] tails(bs, k as nat)[i] by {
                assert(rows(new@)[i] == bs[i].take(k as int));
            }
        }
    }
    (new, gone)
}

/// `sub::each_changes`, with the schema at hand: the new rows, the old ones, and whether keys may change.
#[verifier::spinoff_prover]
pub fn changes_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: &Schema,
    sets: Option<&Vec<SetItem>>,
    wher: &Option<PExpr>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(Pile<Row>, Pile<Row>, bool, bool), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        at_table(db, table@, sc@, head(true, table@)),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            found_cost(db[table@], table@, osets(sets), oev(*wher), args@, db),
            if r is Ok { 2 * r->Ok_0.0@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        ({
            let want = each_changes(db[table@], table@, osets(sets), oev(*wher), args@, db);
            match r {
                Ok((new, gone, look, still)) => {
                    &&& same_db(*old(m), *final(m), db)
                    &&& want == Ok::<(Seq<SRow>, Seq<SRow>), SqlErr>((rows(new@), rows(gone@)))
                    &&& look == looks(db[table@], table@, osets(sets), oev(*wher), args@, db)
                    &&& still == (sets is Some && quiet(db[table@].schema, outs(db[table@], table@, osets(sets), oev(*wher), args@, db)))
                    &&& swap_ok(db[table@], rows(new@), rows(gone@), outs(db[table@], table@, osets(sets), oev(*wher), args@, db), sets is Some, look)
                },
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<(Seq<SRow>, Seq<SRow>), SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(each_rows);
    hide(each_cost);
    hide(wait_reads);
    hide(within);
    hide(schema_wf);
    hide(table_wf);
    proof {
        reveal(each_changes);
        reveal(found_cost);
        reveal(change_query);
    }
    let ghost n = table@;
    let ghost t = db[n];
    proof {
        lemma_table_at(db, n);
        lemma_swap_ok(t, n, osets(sets), oev(*wher), args@, db);
    }
    let width = sc.cols.len();
    let (b, k, scope, look, still) = match each_bound_exec(m, table, sc, sets, wher, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost q = b@;
    let ghost (w, out) = each_bound(t, n, osets(sets), oev(*wher), args@, db)->Ok_0;
    let tabs = one_tab(head_exec(true, table), copy_schema(sc), Ghost(n), Ghost(db));
    let more: Vec<Vec<Tab>> = Vec::new();
    let x = Ready { b, scope, tabs, more };
    assert(tab_tables(x.tabs@, db) =~= tables_of(q.tables, db));
    let both = match each_exec(m, x, args, Ghost(db)) {
        Ok((_, both)) => both,
        Err(e) => return Err(e),
    };
    let ghost bs = rows(both@);
    proof {
        lemma_table_wide(t);
        lemma_change_rows(n, width as nat, w, out, scope_of(n, sc@.cols), args@, db);
        assert(beside_own(bs, out, width as nat));
    }
    let (new, gone) = apart(m, both, k, width);
    Ok((new, gone, look, still))
}

/// What it costs in all, once the rows are known at a cost of `c`.
#[verifier::opaque]
pub open spec fn swap_ends(c: Cost, db: SDb, n: Name, new: Seq<SRow>, gone: Seq<SRow>, out: Seq<SRExpr>, update: bool, look: bool) -> Cost {
    let k = gone.len();
    let a = Cost { peak: c.peak + 2 * k, ..then(c, swap_cost(db[n].schema, out, k, update)) };
    if update {
        ended(a, swapped_rows(db, n, gone, new), n, 2 * k, new.len(), if look { gone } else { Seq::empty() }, k)
    } else {
        ended_gone(a, swapped_rows(db, n, gone, Seq::empty()), n, 2 * k, gone)
    }
}

/// The rows were had for `c` (`b1`), and replaced (`b2`).
proof fn lemma_swap_bill(b0: Work, b1: Work, b2: Work, c: Cost, k: nat, sc: SSchema, out: Seq<SRExpr>, update: bool, ok: bool)
    requires
        spent(b0, b1, c, 2 * k, true),
        spent(b1, b2, swap_cost(sc, out, k, update), 0, ok),
    ensures
        ok ==> b2.held >= 2 * k && spent(
            b0,
            Work { held: (b2.held - 2 * k) as nat, ..b2 },
            Cost { peak: c.peak + 2 * k, ..then(c, swap_cost(sc, out, k, update)) },
            0,
            true,
        ),
        spent(b0, b2, Cost { peak: c.peak + 2 * k, ..then(c, swap_cost(sc, out, k, update)) }, 0, false),
{
    hide(quiet);
}

/// Then the end was settled for `e`.
proof fn lemma_swap_ended(b0: Work, b2: Work, b3: Work, a: Cost, e: Cost, k: nat, ok: bool)
    requires
        b2.held >= 2 * k,
        spent(b0, Work { held: (b2.held - 2 * k) as nat, ..b2 }, a, 0, true),
        spent(b2, b3, e, 0, ok),
    ensures
        ok ==> b3.held >= 2 * k && spent(b0, Work { held: (b3.held - 2 * k) as nat, ..b3 }, then(a, Cost { peak: 2 * k + e.peak, ..e }), 0, true),
        spent(b0, b3, then(a, Cost { peak: 2 * k + e.peak, ..e }), 0, false),
{
}

/// The rows `gone` of the table go, and in an UPDATE `new` come: what is left once they are known, at a cost of `c` since `b0`.
#[verifier::spinoff_prover]
pub fn swap_exec<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sc: &Schema,
    new: Pile<Row>,
    gone: Pile<Row>,
    update: bool,
    look: bool,
    still: bool,
    Ghost(out): Ghost<Seq<SRExpr>>,
    Ghost(b0): Ghost<Work>,
    Ghost(c): Ghost<Cost>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        at_table(db, table@, sc@, head(true, table@)),
        swap_ok(db[table@], rows(new@), rows(gone@), out, update, look),
        still == (update && quiet(sc@, out)),
        spent(b0, old(m).work(), c, 2 * new@.len(), true),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(ended_as(update, swapped_rows(db, table@, rows(gone@), if update { rows(new@) } else { Seq::empty() }))), r),
        paid(b0, final(m).work(), swap_ends(c, db, table@, rows(new@), rows(gone@), out, update, look), r),
{
    hide(schema_wf);
    hide(table_wf);
    hide(insert_all);
    hide(within);
    hide(swap_cost);
    hide(put_cost);
    hide(quiet);
    hide(key_of);
    proof {
        reveal(swap_ok);
        reveal(swap_ends);
        reveal(swapped_rows);
    }
    proof {
        reveal(ended);
        reveal(ended_gone);
    }
    let ghost n = table@;
    let ghost t = db[n];
    let ghost base = without_rows(t.rows, rows(gone@));
    let ghost k = gone@.len();
    let ghost b1 = m.work();
    let ghost view0 = m.view();
    let ghost come: Seq<SRow> = if update { rows(new@) } else { Seq::empty() };
    let hd = head_exec(true, table);
    proof {
        lemma_table_at(db, n);
        lemma_split_rows(sc@, t.rows, rows(gone@));
        assert(rows(new@).len() == new@.len() && rows(gone@).len() == k);
        assert forall|i: int| 0 <= i < gone@.len() implies (#[trigger] gone@[i])@.len() == sc@.cols.len() by {
            assert(rows(gone@)[i].len() == sc@.cols.len());
        }
        assert(wide(gone@, sc@.cols.len()));
        if update {
            assert forall|i: int| 0 <= i < new@.len() implies (#[trigger] new@[i])@.len() == sc@.cols.len() by {
                assert(rows(new@)[i].len() == sc@.cols.len());
            }
            assert(wide(new@, sc@.cols.len()));
        }
    }
    let r = if update {
        become_new(m, &hd, sc, gone.all(), new.all(), still, Ghost(out), Ghost(base), Ghost(n), Ghost(db))
    } else {
        proof {
            assert(insert_all(sc@, base, Seq::empty()) == Ok::<Seq<SRow>, SqlErr>(base)) by {
                reveal(insert_all);
            }
        }
        match remove_rows(m, &hd, sc, gone.all(), Ghost(base), Ghost(n), Ghost(db)) {
            Ok(_) => Ok(()),
            Err(e) => Err(DbErr::Store(e)),
        }
    };
    let ghost b2 = m.work();
    let ghost a = Cost { peak: c.peak + 2 * k, ..then(c, swap_cost(sc@, out, k, update)) };
    proof {
        assert(new@.len() == k);
        assert(swap_cost(sc@, out, k, update) == if update { put_cost(sc@, out, k) } else { move_cost(sc@, k) }) by {
            reveal(swap_cost);
        }
        lemma_swap_bill(b0, b1, b2, c, k, sc@, out, update, !(r matches Err(DbErr::Store(_))));
    }
    let count = gone.len();
    let r = match r {
        Ok(_) => if update {
            proof {
                if !look {
                    lemma_keys_move(sc@, t.rows, base, rows(gone@), rows(new@), insert_all(sc@, base, rows(new@))->Ok_0);
                }
            }
            let r = settle(m, &hd, sc, table, new.all(), gone.all(), look, Ghost(db), Ghost(base));
            proof {
                let d = with_rows(db, n, insert_all(sc@, base, come)->Ok_0);
                let e = settle_cost(d, n, come.len(), if look { rows(gone@) } else { Seq::empty() }, k);
                lemma_swap_ended(b0, b2, m.work(), a, e, k, !(r matches Err(DbErr::Store(_))));
            }
            if let Err(DbErr::Store(e)) = r {
                return Err(DbErr::Store(e));
            }
            m.give(gone.free());
            r
        } else {
            let r = settle_gone(m, hd, copy_schema(sc), table, gone, Ghost(db));
            proof {
                let e = leave_cost(with_rows(db, n, base), n, rows(gone@));
                let w = m.work();
                lemma_swap_ended(b0, b2, Work { held: w.held + k, ..w }, a, e, k, !(r matches Err(DbErr::Store(_))));
            }
            if let Err(DbErr::Store(e)) = r {
                return Err(DbErr::Store(e));
            }
            r
        },
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(e) => {
            m.give(gone.free());
            Err(e)
        },
    };
    m.give(new.free());
    match r {
        Err(e) => {
            proof {
                lemma_stores_map(view0, m.view(), db);
            }
            Err(e)
        },
        Ok(_) => Ok(Out::Count(count as u64)),
    }
}

/// The rows that change were read, and are in memory.
pub open spec fn read_all(c: Cost, n: nat) -> Cost {
    Cost { peak: c.peak + 2 * n, ..c }
}

/// What `sub::each_sem` and `each_ends` are, once the rows are known.
pub proof fn lemma_each_wf(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db_wf(db),
        sets is None ==> tied(db),
        any_waits(args.subs),
    ensures
        sem_one(change_stmt(n, sets, wher), args, db) matches Ok(w) ==> db_wf(w.0),
{
    hide(sem_one);
    hide(insert_all);
    hide(table_wf);
    hide(schema_wf);
    hide(within);
    reveal(swap_ok);
    reveal(swapped_rows);
    lemma_wf_at(db);
    lemma_sem_each(n, sets, wher, args, db);
    reveal(each_sem);
    if db.dom().contains(n) {
        let t = db[n];
        assert(schema_wf(t.schema)) by {
            reveal(table_wf);
        }
        if let Ok((new, gone)) = each_changes(t, n, sets, wher, args, db) {
            lemma_swap_ok(t, n, sets, wher, args, db);
            assert(t == tbl(t.schema, t.rows));
            lemma_split_rows(t.schema, t.rows, gone);
            let base = without_rows(t.rows, gone);
            lemma_insert_all_wf(t.schema, base, coming(sets, new));
            if let Ok(rs) = insert_all(t.schema, base, coming(sets, new)) {
                lemma_db_insert(db, n, tbl(t.schema, rs));
                if sets is None {
                    crate::ties::lemma_kin_rows(db, n, rs);
                    crate::fall::lemma_cut_tied(with_rows(db, n, rs));
                }
            }
        }
    }
}

pub proof fn lemma_each_known(n: Name, sets: Option<Seq<SSetItem>>, wher: Option<SExpr>, args: SArgs, db: SDb)
    requires
        db.dom().contains(n),
    ensures
        ({
            let t = db[n];
            let c = found_cost(t, n, sets, wher, args, db);
            match each_changes(t, n, sets, wher, args, db) {
                Err(e) => each_sem(n, sets, wher, args, db) == Err::<(SDb, nat), SqlErr>(e) && each_ends(n, sets, wher, args, db) == c,
                Ok((new, gone)) => {
                    &&& each_sem(n, sets, wher, args, db) == swapped_rows(db, n, gone, coming(sets, new))
                    &&& each_ends(n, sets, wher, args, db) == swap_ends(c, db, n, new, gone, outs(t, n, sets, wher, args, db), sets is Some, looks(t, n, sets, wher, args, db))
                    &&& no_more(read_all(c, gone.len()), each_ends(n, sets, wher, args, db))
                },
            }
        }),
{
    hide(each_rows);
    hide(each_cost);
    hide(bind_change);
    hide(hidden_cols);
    hide(insert_all);
    reveal(each_changes);
    reveal(found_cost);
    reveal(swap_ends);
    reveal(swapped_rows);
    reveal(outs);
    reveal(looks);
    reveal(each_sem);
    reveal(each_ends);
    reveal(ended);
    reveal(ended_gone);
}

/// `UPDATE`, or without `sets` `DELETE`, when a subquery waits.
#[verifier::spinoff_prover]
pub fn exec_each<M: OrderedMap>(
    m: &mut Meter<M>,
    table: &Vec<u8>,
    sets: Option<&Vec<SetItem>>,
    wher: &Option<PExpr>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        any_waits(args@.subs),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(change_stmt(table@, osets(sets), oev(*wher)), args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(change_stmt(table@, osets(sets), oev(*wher)), args@, db), r),
{
    hide(sem_one);
    hide(any_waits);
    let ghost n = table@;
    let ghost w = oev(*wher);
    let ghost b0 = m.work();
    proof {
        lemma_sem_each(n, osets(sets), w, args@, db);
        lemma_cost_each(n, osets(sets), w, args@, db);
        if db.dom().contains(n) {
            lemma_each_known(n, osets(sets), w, args@, db);
        } else {
            reveal(each_sem);
        }
    }
    let sc = match need_schema(m, table, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost b1 = m.work();
    let (new, gone, look, still) = match changes_exec(m, table, &sc, sets, wher, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    swap_exec(m, table, &sc, new, gone, sets.is_some(), look, still, Ghost(outs(db[n], n, osets(sets), w, args@, db)), Ghost(b1), Ghost(found_cost(db[n], n, osets(sets), w, args@, db)), Ghost(db))
}

} // verus!
