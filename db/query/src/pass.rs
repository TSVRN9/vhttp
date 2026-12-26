//! A stage over tables, in the order that `order` finds best, with what it keeps.
#[cfg(verus_only)]
use crate::ast::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::eval::*;
#[cfg(verus_only)]
use crate::join::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::order::*;
use crate::pile::*;
use crate::query::tail_exec;
#[cfg(verus_only)]
use crate::reach::*;
#[cfg(verus_only)]
use crate::reorder::*;
use crate::reshape::copy_schema;
use crate::scan::*;
#[cfg(verus_only)]
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
use crate::val::*;
use vstd::prelude::*;

verus! {

/// A stage over the tables in the order they have, with what it keeps.
fn written_exec<M: OrderedMap>(m: &mut Meter<M>, st: &Stage, tabs: &Vec<Tab>, Ghost(ts): Ghost<Seq<STable>>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == ts,
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = written_cost(st@, ts);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v@.len()) && v@.len() <= c.peak,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(st@, cross(Seq::empty(), rows_of(ts))) == Ok::<
                Seq<SRow>,
                SqlErr,
            >(rows(v@)) && wide(v@, st.out@.len()),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(
                st@,
                cross(Seq::empty(), rows_of(ts)),
            ) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(cross);
    assert(tab_rows(tabs@, db) =~= rows_of(ts));
    match collect_scan(m, st, tabs, Ghost(db)) {
        Err(e) => Err(DbErr::Store(e)),
        Ok(Err(e)) => Err(DbErr::Sql(e)),
        Ok(Ok(rs)) => Ok(rs),
    }
}

// ---- the stage in the other order ----

fn renum_exec<'a>(e: &XExpr<'a>, at: &Vec<usize>) -> (r: XExpr<'a>)
    ensures
        rv(r) == renum(rv(*e), at@),
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v.copy()),
        RExpr::Col(i) => if *i < at.len() {
            RExpr::Col(at[*i])
        } else {
            RExpr::Col(*i)
        },
        RExpr::Not(x) => RExpr::Not(Box::new(renum_exec(x, at))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(renum_exec(x, at))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(renum_exec(x, at))),
        RExpr::Bin(o, l, r) => RExpr::Bin(*o, Box::new(renum_exec(l, at)), Box::new(renum_exec(r, at))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(renum_exec(c, at)), Box::new(renum_exec(a, at)), Box::new(renum_exec(b, at))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(*f, Box::new(renum_exec(c, at)), Box::new(renum_exec(a, at)), Box::new(renum_exec(b, at))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(renum_exec(a, at)), Box::new(renum_exec(b, at))),
        RExpr::Fun(f, x) => RExpr::Fun(*f, Box::new(renum_exec(x, at))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(renum_exec(x, at)), *vs),
    }
}

/// `places`
fn places_exec(tabs: &Vec<Tab>, starts: &Vec<usize>, o: &Vec<usize>) -> (r: Vec<usize>)
    requires
        starts_ok(starts@, schemas(tabs@)),
        is_order(ints(o@), tabs@.len()),
        width(schemas(tabs@)) <= usize::MAX,
    ensures
        r@ == places(schemas(tabs@), ints(o@)),
{
    let ghost ss = schemas(tabs@);
    let ghost io = ints(o@);
    let ghost sp = perm(ss, io);
    let n = starts[tabs.len()];
    let mut at: Vec<usize> = Vec::new();
    while at.len() < n
        invariant
            at@.len() <= n,
        decreases n - at@.len(),
    {
        at.push(0);
    }
    proof {
        lemma_perm_width(ss, io);
    }
    let mut pos: usize = 0;
    let mut k = 0;
    while k < o.len()
        invariant
            k <= o@.len(),
            ss == schemas(tabs@),
            io == ints(o@),
            sp == perm(ss, io),
            starts_ok(starts@, ss),
            is_order(io, tabs@.len()),
            width(ss) == n,
            width(sp) == n,
            at@.len() == n,
            pos == start(sp, k as int),
            forall|h: int, j: int|
                0 <= h < k && 0 <= j < ss[io[h]].cols.len() ==> at@[start(ss, #[trigger] io[h]) + j] == #[trigger] (start(sp, h) + j),
        decreases o@.len() - k,
    {
        let i = o[k];
        assert(io[k as int] == i);
        let w = tabs[i].schema.cols.len();
        let from = starts[i];
        proof {
            assert(io[k as int] == i);
            assert(ss[i as int].cols.len() == w);
            assert(sp[k as int] == ss[i as int]);
            lemma_start_up(ss, i + 1, ss.len() as int);
            lemma_start_up(sp, k + 1, sp.len() as int);
        }
        let mut j = 0;
        while j < w
            invariant
                j <= w,
                k < o@.len(),
                ss == schemas(tabs@),
                io == ints(o@),
                is_order(io, tabs@.len()),
                i == io[k as int],
                w == ss[i as int].cols.len(),
                from == start(ss, i as int),
                pos == start(sp, k as int),
                from + w <= n,
                pos + w <= n,
                at@.len() == n,
                forall|h: int, j: int|
                    0 <= h < k && 0 <= j < ss[io[h]].cols.len() ==> at@[start(ss, #[trigger] io[h]) + j] == #[trigger] (start(sp, h) + j),
                forall|c: int| 0 <= c < j ==> at@[from + c] == #[trigger] (pos + c),
            decreases w - j,
        {
            let ghost was = at@;
            at.set(from + j, pos + j);
            proof {
                assert forall|h: int, c: int| 0 <= h < k && 0 <= c < ss[io[h]].cols.len() implies at@[start(ss, #[trigger] io[h]) + c]
                    == #[trigger] (start(sp, h) + c) by {
                    lemma_apart(ss, io, h, c, k as int, j as int);
                    assert(was[start(ss, io[h]) + c] == start(sp, h) + c);
                    lemma_start_up(ss, io[h] + 1, ss.len() as int);
                }
            }
            j += 1;
        }
        pos += w;
        proof {
            assert forall|h: int, c: int| 0 <= h < k + 1 && 0 <= c < ss[io[h]].cols.len() implies at@[start(ss, #[trigger] io[h]) + c]
                == #[trigger] (start(sp, h) + c) by {
                if h == k {
                    assert(at@[from + c] == start(sp, k as int) + c);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|c: int| 0 <= c < n implies at@[c] == places(ss, io)[c] by {
            let i = lemma_table_of(ss, c, ss.len() as int);
            lemma_order_all(io, ss.len(), i);
            let h = choose|h: int| 0 <= h < io.len() && io[h] == i;
            let j = c - start(ss, i);
            lemma_moved(ss, io, h, j);
            assert(at@[start(ss, io[h]) + j] == start(sp, h) + j);
        }
        assert(at@ =~= places(ss, io));
    }
    at
}

/// Columns of different tables are different.
proof fn lemma_apart(ss: Seq<SSchema>, o: Seq<int>, h: int, c: int, k: int, j: int)
    requires
        is_order(o, ss.len()),
        0 <= h < k < o.len(),
        0 <= c < ss[o[h]].cols.len(),
        0 <= j < ss[o[k]].cols.len(),
    ensures
        start(ss, o[h]) + c != start(ss, o[k]) + j,
{
    if start(ss, o[h]) + c == start(ss, o[k]) + j {
        let x = start(ss, o[h]) + c;
        assert(col_in(ss, o[h], x) && col_in(ss, o[k], x));
        lemma_one_table(ss, o[h], o[k], x);
    }
}

/// `lead_cols`
fn lead_cols_exec(tabs: &Vec<Tab>, starts: &Vec<usize>) -> (r: Vec<usize>)
    requires
        starts_ok(starts@, schemas(tabs@)),
        width(schemas(tabs@)) <= usize::MAX,
        pks_in(schemas(tabs@)),
    ensures
        r@ == lead_cols(schemas(tabs@), 0),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] < width(schemas(tabs@)),
{
    let ghost ss = schemas(tabs@);
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(ss.skip(0) =~= ss);
    assert(out@ + lead_cols(ss, 0) =~= lead_cols(ss, 0));
    while i < tabs.len()
        invariant
            i <= tabs@.len(),
            ss == schemas(tabs@),
            starts_ok(starts@, ss),
            pks_in(ss),
            width(ss) <= usize::MAX,
            out@ + lead_cols(ss.skip(i as int), start(ss, i as int)) == lead_cols(ss, 0),
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] < width(ss),
        decreases tabs@.len() - i,
    {
        let base = starts[i];
        let pk = &tabs[i].schema.pk;
        let ghost was = out@;
        let ghost mine = ss[i as int].pk.map_values(|j: usize| (base + j) as usize);
        proof {
            assert(ss[i as int].pk == pk@);
            lemma_start_up(ss, i + 1, ss.len() as int);
            assert(ss.skip(i as int)[0] == ss[i as int]);
            assert(ss.skip(i as int).skip(1) =~= ss.skip(i + 1));
            assert(mine.take(0) =~= Seq::empty());
            assert(out@ =~= was + mine.take(0));
        }
        let mut j = 0;
        while j < pk.len()
            invariant
                j <= pk@.len(),
                i < ss.len(),
                pks_in(ss),
                ss[i as int].pk == pk@,
                base == start(ss, i as int),
                start(ss, i + 1) <= width(ss) <= usize::MAX,
                mine == ss[i as int].pk.map_values(|j: usize| (base + j) as usize),
                out@ == was + mine.take(j as int),
                forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] < width(ss),
            decreases pk@.len() - j,
        {
            assert(ss[i as int].pk[j as int] < ss[i as int].cols.len());
            out.push(base + pk[j]);
            assert(mine.take(j + 1) =~= mine.take(j as int).push(mine[j as int]));
            assert(out@ =~= was + mine.take(j + 1));
            j += 1;
        }
        proof {
            assert(mine.take(j as int) =~= mine);
            let rest = lead_cols(ss.skip(i + 1), start(ss, i + 1));
            assert(was + (mine + rest) =~= was + mine + rest);
        }
        i += 1;
    }
    assert(out@ + lead_cols(ss.skip(i as int), start(ss, i as int)) =~= out@);
    out
}

fn turned_exec<'a>(pred: &XExpr<'a>, tabs: &Vec<Tab>, starts: &Vec<usize>, o: &Vec<usize>, keys: &Vec<usize>) -> (r: Stage<'a>)
    requires
        starts_ok(starts@, schemas(tabs@)),
        is_order(ints(o@), tabs@.len()),
        width(schemas(tabs@)) <= usize::MAX,
        keys@ == lead_cols(schemas(tabs@), 0),
        forall|i: int| 0 <= i < keys@.len() ==> #[trigger] keys@[i] < width(schemas(tabs@)),
    ensures
        r@ == turned_stage(rv(*pred), schemas(tabs@), ints(o@)),
        r.cap is None,
        r.out@.len() >= keys@.len(),
{
    let ghost ss = schemas(tabs@);
    let at = places_exec(tabs, starts, o);
    let ghost want = turned_stage(rv(*pred), ss, ints(o@)).out;
    let mut out: Vec<XExpr> = Vec::new();
    let mut i = 0;
    while i < keys.len()
        invariant
            i <= keys@.len(),
            out@.len() == i,
            at@.len() == width(ss),
            at@ == places(ss, ints(o@)),
            keys@ == lead_cols(ss, 0),
            want == turned_stage(rv(*pred), ss, ints(o@)).out,
            forall|i: int| 0 <= i < keys@.len() ==> #[trigger] keys@[i] < width(ss),
            forall|k: int| 0 <= k < i ==> rv(#[trigger] out@[k]) == want[k],
        decreases keys@.len() - i,
    {
        out.push(RExpr::Col(at[keys[i]]));
        i += 1;
    }
    let mut c = 0;
    while c < at.len()
        invariant
            c <= at@.len(),
            out@.len() == keys@.len() + c,
            at@.len() == width(ss) <= usize::MAX,
            at@ == places(ss, ints(o@)),
            keys@ == lead_cols(ss, 0),
            want == turned_stage(rv(*pred), ss, ints(o@)).out,
            forall|k: int| 0 <= k < out@.len() ==> rv(#[trigger] out@[k]) == want[k],
        decreases at@.len() - c,
    {
        out.push(RExpr::Col(at[c]));
        c += 1;
    }
    assert(rvs(out@) =~= want);
    Stage { pred: renum_exec(pred, &at), out, cap: None }
}

fn perm_tabs(tabs: &Vec<Tab>, o: &Vec<usize>, Ghost(db): Ghost<SDb>) -> (r: Vec<Tab>)
    requires
        tabs_ok(tabs@, db),
        is_order(ints(o@), tabs@.len()),
    ensures
        tabs_ok(r@, db),
        tab_tables(r@, db) == perm(tab_tables(tabs@, db), ints(o@)),
{
    let mut out: Vec<Tab> = Vec::new();
    let mut k = 0;
    while k < o.len()
        invariant
            k <= o@.len(),
            out@.len() == k,
            tabs_ok(tabs@, db),
            is_order(ints(o@), tabs@.len()),
            forall|h: int| 0 <= h < k ==> tab_ok(#[trigger] out@[h], db) && out@[h].name@ == tabs@[ints(o@)[h]].name@,
        decreases o@.len() - k,
    {
        assert(ints(o@)[k as int] == o@[k as int]);
        let t = &tabs[o[k]];
        assert(tab_ok(tabs@[o@[k as int] as int], db));
        out.push(Tab { name: Ghost(t.name@), head: copy_bytes(t.head.as_slice()), schema: copy_schema(&t.schema) });
        k += 1;
    }
    assert(tab_tables(out@, db) =~= perm(tab_tables(tabs@, db), ints(o@)));
    out
}

// ---- the rows in their places ----

/// Takes the first `k` columns off each row.
fn strip(v: Pile<Row>, k: usize, Ghost(ss): Ghost<Seq<SSchema>>, Ghost(want): Ghost<Seq<SRow>>) -> (r: Pile<Row>)
    requires
        k == lead_cols(ss, 0).len(),
        rows(v@) == want.map_values(|w: SRow| keyed(ss, w)),
    ensures
        rows(r@) == want,
        r@.len() == v@.len(),
{
    let ghost all = want.map_values(|w: SRow| keyed(ss, w));
    let ghost v0 = v@;
    let mut v = v;
    let mut i = 0;
    assert(rows(v0).len() == v0.len());
    while i < v.len()
        invariant
            i <= v@.len(),
            v@.len() == v0.len() == want.len(),
            k == lead_cols(ss, 0).len(),
            rows(v0) == all,
            all == want.map_values(|w: SRow| keyed(ss, w)),
            forall|j: int| 0 <= j < i ==> vals(#[trigger] v@[j]@) == want[j],
            forall|j: int| i <= j < v@.len() ==> #[trigger] v@[j] == v0[j],
        decreases v@.len() - i,
    {
        proof {
            assert(v@[i as int] == v0[i as int]);
            assert(rows(v0)[i as int] == vals(v0[i as int]@));
            assert(all[i as int] == keyed(ss, want[i as int]));
            assert(keyed(ss, want[i as int]).skip(k as int) =~= want[i as int]);
            assert(vals(v0[i as int]@).len() == v0[i as int]@.len());
        }
        let x = tail_exec(v.at(i), k);
        v.set(i, x);
        i += 1;
    }
    assert(rows(v@) =~= want);
    v
}

fn all_false(n: usize) -> (r: Vec<bool>)
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> !#[trigger] r@[i],
{
    let mut v: Vec<bool> = Vec::new();
    while v.len() < n
        invariant
            v@.len() <= n,
            forall|i: int| 0 <= i < v@.len() ==> !#[trigger] v@[i],
        decreases n - v@.len(),
    {
        v.push(false);
    }
    v
}

/// The tables of a database can be gone over in any order.
proof fn lemma_tables_ok<M: OrderedMap>(m: M, tabs: Seq<Tab>, db: SDb)
    requires
        ready(m, db),
        tabs_ok(tabs, db),
        width(schemas(tabs)) <= usize::MAX,
    ensures
        tables_ok(tab_tables(tabs, db)),
        schemas(tabs) == schemas_of(tab_tables(tabs, db)),
{
    let ts = tab_tables(tabs, db);
    assert forall|i: int| 0 <= i < ts.len() implies table_wf(#[trigger] ts[i]) && ts[i].schema == tabs[i].schema@ by {
        assert(tab_ok(tabs[i], db));
        lemma_ready_wf(m, db, tabs[i].name@);
    }
    assert(schemas(tabs) =~= schemas_of(ts));
    assert forall|i: int, j: int| 0 <= i < schemas_of(ts).len() && 0 <= j < schemas_of(ts)[i].pk.len() implies #[trigger] schemas_of(ts)[i].pk[j]
        < schemas_of(ts)[i].cols.len() by {
        assert(table_wf(ts[i]));
        assert(ts[i].schema.pk[j] < ts[i].schema.cols.len());
    }
    assert forall|i: int, j: int| 0 <= i < ts.len() && 0 <= j < ts[i].rows.len() implies (#[trigger] ts[i].rows[j]).len() == ts[i].schema.cols.len() by {
        assert(table_wf(ts[i]));
        assert(row_ok(ts[i].schema, ts[i].rows[j]));
    }
}

/// A stage over the tables, with what it keeps.
#[verifier::spinoff_prover]
pub fn pass_exec<M: OrderedMap>(m: &mut Meter<M>, st: &Stage, tabs: &Vec<Tab>, Ghost(ts): Ghost<Seq<STable>>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == ts,
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = pass_cost(st@, ts);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v@.len()) && v@.len() <= c.peak,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(st@, cross(Seq::empty(), rows_of(ts))) == Ok::<
                Seq<SRow>,
                SqlErr,
            >(rows(v@)) && wide(v@, st.out@.len()),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(
                st@,
                cross(Seq::empty(), rows_of(ts)),
            ) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(written_cost);
    hide(collect);
    hide(cross);
    hide(sort_cost);
    let ghost ss = schemas(tabs@);
    proof {
        assert(ss =~= schemas_of(ts)) by {
            assert forall|i: int| 0 <= i < ss.len() implies ss[i] == schemas_of(ts)[i] by {
                assert(tab_ok(tabs@[i], db));
            }
        }
        lemma_order_of(st@, ss);
    }
    if st.cap.is_none() {
        if let Some(starts) = starts_exec(tabs) {
            proof {
                assert(starts@[ss.len() as int] == width(ss));
            }
            if let Some(o) = order_exec(&st.pred, tabs, &starts, Ghost(st@)) {
                return reordered_exec(m, st, tabs, &starts, &o, Ghost(ts), Ghost(db));
            }
        } else {
            reveal(order_of);
        }
    } else {
        reveal(order_of);
    }
    written_exec(m, st, tabs, Ghost(ts), Ghost(db))
}

/// `pass_exec`, with the tables in the order `o`.
#[verifier::spinoff_prover]
fn reordered_exec<M: OrderedMap>(m: &mut Meter<M>, st: &Stage, tabs: &Vec<Tab>, starts: &Vec<usize>, o: &Vec<usize>, Ghost(ts): Ghost<Seq<STable>>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tab_tables(tabs@, db) == ts,
        starts_ok(starts@, schemas(tabs@)),
        schemas(tabs@) == schemas_of(ts),
        order_of(st@, schemas_of(ts)) == Some(ints(o@)),
    ensures
        final(m).base() == old(m).base(),
        ({
            let c = pass_cost(st@, ts);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v@.len()) && v@.len() <= c.peak,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(st@, cross(Seq::empty(), rows_of(ts))) == Ok::<
                Seq<SRow>,
                SqlErr,
            >(rows(v@)) && wide(v@, st.out@.len()),
            Err(DbErr::Sql(e)) => ready(*final(m), db) && final(m).view() == old(m).view() && collect(
                st@,
                cross(Seq::empty(), rows_of(ts)),
            ) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect_cost);
    hide(given);
    hide(kept_of);
    hide(collect);
    hide(cross);
    hide(sort_cost);
    hide(tabs_ok);
    hide(tables_ok);
    hide(turned_stage);
    hide(passed);
    hide(all_tell);
    let ghost ss = schemas(tabs@);
    let ghost io = ints(o@);
    let ghost b0 = m.work();
    let ghost tp = perm(ts, io);
    proof {
        lemma_order_of(st@, ss);
        lemma_tables_ok(*m, tabs@, db);
        reveal(tables_ok);
    }
    let keys = lead_cols_exec(tabs, starts);
    let turned = turned_exec(&st.pred, tabs, starts, o, &keys);
    let there = perm_tabs(tabs, o, Ghost(db));
    let ghost w0 = written_cost(turned@, tp);
    let rs = match written_exec(m, &turned, &there, Ghost(tp), Ghost(db)) {
        Ok(rs) => rs,
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(_)) => return written_exec(m, st, tabs, Ghost(ts), Ghost(db)),
    };
    let ghost b1 = m.work();
    let desc = all_false(keys.len());
    let mut t = Tally::new();
    let ghost found = rows(rs@);
    let ghost h = rs@.len();
    let rs = sort_exec(&mut t, rs, &desc, Ghost(turned@.out.len()));
    m.compared(Ghost(t.n()));
    let ghost good = passed(st@.pred, all_rows(ts));
    proof {
        lemma_reordered(st@.pred, ts, io, found, desc@);
    }
    let rs = strip(rs, keys.len(), Ghost(ss), Ghost(good));
    let r = collect_exec(m, st, rs.all());
    proof {
        lemma_only_passed(st@, Ok(Seq::empty()), all_rows(ts));
        reveal(collect);
        assert(rows(rs@).len() == h);
    }
    let ghost b3 = m.work();
    m.give(rs.free());
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

} // verus!
