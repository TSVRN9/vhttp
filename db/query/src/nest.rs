//! Runs a query and its subqueries, as `sub` says.
use crate::ast::*;
use crate::bind::*;
use crate::change::DbErr;
#[cfg(verus_only)]
use crate::cost::*;
#[cfg(verus_only)]
use crate::eval::*;
use crate::exec::*;
use crate::join::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::map::*;
use crate::meter::*;
use crate::pile::*;
use crate::query::*;
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
#[cfg(verus_only)]
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::united::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

/// The map is as it was, and holds `db`.
pub open spec fn same_db<M: OrderedMap>(a: Meter<M>, b: Meter<M>, db: SDb) -> bool {
    ready(b, db) && b.view() == a.view()
}

pub open spec fn reading(n: nat) -> Cost {
    Cost { reads: n, ..free_of_charge() }
}

#[verifier::truncate]
fn nth_after(n: usize, i: usize) -> (r: usize)
    ensures
        r == (n + i) as usize,
{
    (n as u128 + i as u128) as usize
}

pub fn nulls_exec(n: usize) -> (r: Row)
    ensures
        vals(r@) == nulls(n as nat),
{
    let mut r: Row = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] r@[j])@ == Val::<Seq<u8>>::Null,
        decreases n - i,
    {
        r.push(Val::Null);
        i += 1;
    }
    assert(vals(r@) =~= nulls(n as nat));
    r
}

fn any_waits_exec(subs: &Vec<Sub>) -> (r: bool)
    ensures
        r == any_waits(subsv(subs@)),
{
    let mut i = 0;
    while i < subs.len()
        invariant
            i <= subs@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] subsv(subs@)[j] is Each),
        decreases subs@.len() - i,
    {
        assert(subsv(subs@)[i as int] == subs@[i as int]@);
        if matches!(&subs[i], Sub::Each { .. }) {
            return true;
        }
        i += 1;
    }
    false
}

// ---- binding ----

/// The first of an empty list.
proof fn lemma_none(params: Seq<SVal>, outer: Seq<SLevel>, n: nat, db: SDb)
    ensures
        hidden_cols(Seq::empty(), params, outer, n, db) == Ok::<Seq<Hidden>, SqlErr>(Seq::empty()),
        wait_reads(Seq::empty()) == 0,
        sub_vals(Seq::empty(), params, outer, db) == Ok::<SRow, SqlErr>(Seq::empty()),
        vals_cost(Seq::empty(), params, outer, db) == free_of_charge(),
{
}

proof fn lemma_none_wide(args: SArgs, sc: Scope, db: SDb)
    ensures
        widen(Seq::empty(), args, sc, db) == Ok::<Seq<SRow>, SqlErr>(Seq::empty()),
        widen_cost(Seq::empty(), args, sc, db) == free_of_charge(),
{
}

proof fn lemma_none_known(ps: Seq<SVal>, db: SDb)
    ensures
        known_subs(Seq::empty(), ps, db) == Ok::<Seq<SSub>, SqlErr>(Seq::empty()),
        knowns_cost(Seq::empty(), ps, db) == free_of_charge(),
{
}

/// One more, and what an error of it means for all.
proof fn lemma_hidden_next(subs: Seq<SSub>, i: int, params: Seq<SVal>, outer: Seq<SLevel>, n: nat, db: SDb)
    requires
        0 <= i < subs.len(),
    ensures
        hidden_cols(subs.take(i + 1), params, outer, n, db) == match hidden_cols(subs.take(i), params, outer, n, db) {
            Err(e) => Err(e),
            Ok(v) => match hidden_col(subs[i], params, outer, (n + v.len()) as usize, db) {
                Err(e) => Err(e),
                Ok(h) => Ok(v.push(h)),
            },
        },
        hidden_cols(subs.take(i + 1), params, outer, n, db) matches Err(e) ==> hidden_cols(subs, params, outer, n, db) == Err::<Seq<Hidden>, SqlErr>(e),
        wait_reads(subs.take(i)) + own_reads(subs[i]) == wait_reads(subs.take(i + 1)) <= wait_reads(subs),
    decreases subs.len() - i,
{
    hide(hidden_cols);
    hide(hidden_col);
    hide(wait_reads);
    hide(own_reads);
    assert(subs.take(i + 1).drop_last() =~= subs.take(i));
    assert(subs.take(i + 1).last() == subs[i]);
    lemma_hidden_last(subs.take(i + 1), params, outer, n, db);
    if i + 1 < subs.len() {
        lemma_hidden_next(subs, i + 1, params, outer, n, db);
    } else {
        assert(subs.take(i + 1) =~= subs);
    }
}

/// `sub::hidden_col`
#[verifier::spinoff_prover]
fn hidden_col_exec<M: OrderedMap>(m: &mut Meter<M>, s: &Sub, params: &Vec<Value>, o: &Outer, at: usize, Ghost(db): Ghost<SDb>) -> (r: Result<
    Hidden,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(own_reads(s@)), 0, true),
        ({
            let want = hidden_col(s@, vals(params@), outerv(Some(o)), at, db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<Hidden, SqlErr>(v),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<Hidden, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases s, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_comp);
    hide(comp_reads);
    hide(hidden_col);
    hide(own_reads);
    hide(outerv);
    proof {
        lemma_each(*s);
        lemma_hidden_col(s@, vals(params@), outerv(Some(o)), at, db);
    }
    match s {
        Sub::Known { .. } => Ok(None),
        Sub::Each { of, q, subs } => {
            if matches!(of, Use::List) {
                return Ok(None);
            }
            let args = Args { params, subs, outer: Some(o) };
            assert(args@ == SArgs { params: vals(params@), subs: subsv(subs@), outer: outerv(Some(o)) });
            let x = match bind_comp_exec(m, q, args, Ghost(db)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let tys = x.tys_exec();
            if matches!(of, Use::Exists) {
                Ok(Some((at, Some(Ty::Bool))))
            } else if tys.len() != 1 {
                Err(DbErr::Sql(SqlErr::WrongCount))
            } else {
                Ok(Some((at, tys[0])))
            }
        },
    }
}

/// `sub::hidden_cols`, for a query with the columns `scope` in the rows `up`.
fn hidden_exec<M: OrderedMap>(m: &mut Meter<M>, subs: &Vec<Sub>, params: &Vec<Value>, up: Option<&Outer>, scope: &Vec<ScopeCol>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Vec<Hidden>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(wait_reads(subsv(subs@))), 0, true),
        ({
            let sc = scopev(scope@);
            let want = hidden_cols(subsv(subs@), vals(params@), outerv(up).push(level(sc, nulls(sc.len()))), sc.len(), db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<Seq<Hidden>, SqlErr>(v@),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<Seq<Hidden>, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases subs, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(hidden_cols);
    hide(hidden_col);
    hide(wait_reads);
    hide(own_reads);
    hide(outerv);
    let ghost all = subsv(subs@);
    let ghost sc = scopev(scope@);
    let n = scope.len();
    let row = nulls_exec(n);
    let o = Outer { up, scope, row: &row };
    let ghost outer = outerv(up).push(level(sc, nulls(sc.len())));
    assert(outerv(Some(&o)) == outer) by {
        reveal_with_fuel(outerv, 2);
    }
    proof {
        lemma_none(vals(params@), outer, n as nat, db);
    }
    let mut out: Vec<Hidden> = Vec::new();
    let mut i: usize = 0;
    assert(all.take(0) =~= Seq::empty());
    assert(out@ =~= Seq::empty());
    while i < subs.len()
        invariant
            i <= subs@.len(),
            all == subsv(subs@),
            sc == scopev(scope@),
            n == sc.len(),
            outerv(Some(&o)) == outer,
            outer == outerv(up).push(level(sc, nulls(sc.len()))),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            out@.len() == i,
            hidden_cols(all.take(i as int), vals(params@), outer, n as nat, db) == Ok::<Seq<Hidden>, SqlErr>(out@),
            spent(old(m).work(), m.work(), reading(wait_reads(all.take(i as int))), 0, true),
        decreases subs@.len() - i,
    {
        proof {
            assert(all[i as int] == subs@[i as int]@);
            lemma_hidden_next(all, i as int, vals(params@), outer, n as nat, db);
        }
        let h = match hidden_col_exec(m, &subs[i], params, &o, nth_after(n, i), Ghost(db)) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        out.push(h);
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    Ok(out)
}

/// A query that is bound, what its columns are called, and its tables.
pub struct Ready<'a> {
    pub b: Query<'a>,
    pub scope: Vec<ScopeCol>,
    pub tabs: Vec<Tab>,
    pub more: Vec<Vec<Tab>>,
}

impl<'a> Ready<'a> {
    pub open spec fn ok(&self, db: SDb) -> bool {
        &&& tabs_ok(self.tabs@, db)
        &&& tab_tables(self.tabs@, db) == tables_of(self.b@.tables, db)
        &&& more_ok(self.more@, self.b@.steps, db)
        &&& self.b.desc@.len() <= self.b.out@.len()
    }
}

/// `sub::bind_sel`
#[verifier::spinoff_prover]
pub fn bind_sel_exec<'a, M: OrderedMap>(m: &mut Meter<M>, q: &Select, args: Args<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<Ready<'a>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), reading(bind_reads(q@, args@.subs)), 0, true),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.ok(db) && bind_sel(q@, args@, db) == Ok::<(Scope, SQuery), SqlErr>(
                (scopev(x.scope@), x.b@),
            ),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && bind_sel(q@, args@, db) == Err::<(Scope, SQuery), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 1nat,
{
    hide(schema_wf);
    hide(db_wf);
    hide(bind_from);
    hide(stores);
    hide(bind_select);
    hide(from_len);
    hide(tabs_for);
    hide(tabs_ok);
    hide(more_ok);
    hide(same_steps);
    hide(bind_sel);
    hide(bind_reads);
    hide(hidden_cols);
    hide(wait_reads);
    hide(outerv);
    proof {
        lemma_bind_sel(q@, args@, db);
    }
    let (f, tabs, more) = match exec_from(m, q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let ghost f0 = f@;
    let cols = match hidden_exec(m, args.subs, args.params, args.outer, &f.scope, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let (b, scope) = match bind_select_exec(q, f, args, &cols, Ghost(db)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    proof {
        lemma_query_tabs(tabs@, more@, f0, b@, db);
    }
    Ok(Ready { b, scope, tabs, more })
}

// ---- running ----

/// The rows of a query, and of its columns the names, the number and the type of the first.
pub struct Given {
    pub cols: Vec<Vec<u8>>,
    pub width: usize,
    pub ty: Option<Ty>,
    pub rows: Pile<Row>,
}

impl Given {
    pub open spec fn of(&self, r: Res<(SQuery, Seq<SRow>)>) -> bool {
        r matches Ok((b, rs)) && names(self.cols@) == b.names && self.width == b.tys.len() && self.ty == first_ty(b.tys) && rows(self.rows@) == rs
    }
}

/// `sub::select_rows`
#[verifier::spinoff_prover]
pub fn rows_exec<M: OrderedMap>(m: &mut Meter<M>, q: &Select, u: Option<Use>, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Given, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            select_cost(q@, u, args@, db),
            if r is Ok { r->Ok_0.rows@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(select_rows(q@, u, args@, db)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && select_rows(q@, u, args@, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 3nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(bind_sel);
    hide(bind_reads);
    hide(select_rows);
    hide(select_cost);
    let ghost w0 = m.work();
    let ghost n = bind_reads(q@, args@.subs);
    proof {
        lemma_select_rows(q@, u, args@, db);
    }
    let x = match bind_sel_exec(m, q, args, Ghost(db)) {
        Ok(x) => x,
        Err(e) => {
            return Err(e);
        },
    };
    bound_exec(m, x, u, args, Ghost(q@), Ghost(w0), Ghost(db))
}

/// The query of `rows_exec`, bound. `w0`: before its schemas were read.
#[verifier::spinoff_prover]
pub fn bound_exec<M: OrderedMap>(m: &mut Meter<M>, x: Ready, u: Option<Use>, args: Args, Ghost(q): Ghost<SSelect>, Ghost(w0): Ghost<Work>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<Given, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        x.ok(db),
        bind_sel(q, args@, db) == Ok::<(Scope, SQuery), SqlErr>((scopev(x.scope@), x.b@)),
        spent(w0, old(m).work(), reading(bind_reads(q, args@.subs)), 0, true),
    ensures
        final(m).base() == old(m).base(),
        spent(
            w0,
            final(m).work(),
            select_cost(q, u, args@, db),
            if r is Ok { r->Ok_0.rows@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(x) => same_db(*old(m), *final(m), db) && x.of(select_rows(q, u, args@, db)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && select_rows(q, u, args@, db) == Err::<(SQuery, Seq<SRow>), SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 2nat, 1nat,
{
    hide(stores);
    hide(db_wf);
    hide(tabs_ok);
    hide(more_ok);
    hide(bind_sel);
    hide(run_query);
    hide(query_cost);
    hide(each_rows);
    hide(each_cost);
    hide(bind_reads);
    hide(select_rows);
    hide(select_cost);
    hide(used_as);
    hide(after);
    let ghost w1 = m.work();
    proof {
        lemma_select_rows(q, u, args@, db);
    }
    let ghost n = bind_reads(q, args@.subs);
    let Ready { b, scope, tabs, more } = x;
    let b = used_exec(b, u);
    let ghost sq = b@;
    let width = b.tys.len();
    let ty = if b.tys.len() > 0 {
        b.tys[0]
    } else {
        None
    };
    let waits = any_waits_exec(args.subs);
    let r = if waits {
        each_exec(m, Ready { b, scope, tabs, more }, args, Ghost(db))
    } else {
        run_query_exec(m, b, &tabs, &more, Ghost(db))
    };
    proof {
        let c = if waits { each_cost(sq, scopev(scope@), args@, db) } else { query_cost(sq, db) };
        let kept = if r is Ok { r->Ok_0.1@.len() } else { 0 };
        lemma_after(w0, w1, m.work(), n, c, kept, !(r matches Err(DbErr::Store(_))));
    }
    match r {
        Ok((cols, rows)) => Ok(Given { cols, width, ty, rows }),
        Err(e) => Err(e),
    }
}

/// The beginning of `sub::before`, and the first pass of the query itself.
fn before_exec<'a>(b: Beginning<'a>, n: usize, Ghost(q): Ghost<SQuery>) -> (r: (Beginning<'a>, Stage<'a>))
    requires
        b.of(q),
    ensures
        r.0.of(before(q, n as nat)),
        r.1@ == first_stage(q),
{
    let Beginning { base, steps, first } = b;
    let few = own_stage(&early_exec(&first.pred, n), n);
    (Beginning { base, steps, first: few }, first)
}

/// `sub::after_widen`. The rows `src` go.
#[verifier::spinoff_prover]
pub fn widened_exec<M: OrderedMap>(m: &mut Meter<M>, src: Pile<Row>, first: &Stage, end: Ending, Ghost(q): Ghost<SQuery>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        first@ == first_stage(q),
        end.of(q),
        old(m).work().held >= src@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (a, b, k) = (old(m).work(), final(m).work(), src@.len());
            let n = acc_len(collect(first_stage(q), rows(src@)));
            &&& b.reads == a.reads
            &&& b.writes == a.writes
            &&& a.cmps <= b.cmps <= a.cmps + end_cmps(q, n)
            &&& b.held == a.held - k + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& a.peak <= b.peak <= most(a.peak, a.held + k + end_peak(q, n))
        }),
        match r {
            Ok(v) => after_widen(q, rows(src@)) == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
            Err(e) => after_widen(q, rows(src@)) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    hide(first_stage);
    hide(collect);
    hide(end_query);
    hide(end_cmps);
    hide(end_peak);
    let r = collect_exec(m, first, src.all());
    m.give(src.free());
    let rs = match r {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    assert(rows(rs@).len() == rs@.len());
    assert(rvs(first.out@).len() == first.out@.len());
    end_exec(m, rs, end, Ghost(q))
}

/// The rows of `sub::before`, and the first pass of the query itself.
#[verifier::spinoff_prover]
fn few_exec<'a, M: OrderedMap>(m: &mut Meter<M>, x: Ready<'a>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Pile<Row>, Stage<'a>, Ending<'a>, Vec<Vec<u8>>, Vec<ScopeCol>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        x.ok(db),
    ensures
        !(r matches Err(DbErr::Store(_))) ==> final(m).view() == old(m).view(),
        !(r matches Err(DbErr::Store(_))) ==> ready(*final(m), db),
        final(m).base() == old(m).base(),
        ({
            let c = first_cost(before(x.b@, scopev(x.scope@).len()), db);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, 0, v.0@.len()) && v.0@.len() <= c.peak && v.0@.len() <= final(m).work().held,
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, 0, 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && v.1@ == first_stage(x.b@) && v.2.of(x.b@) && names(v.3@) == x.b@.names && scopev(v.4@) == scopev(x.scope@) && first_rows(before(x.b@, scopev(x.scope@).len()), db) == Ok::<Seq<SRow>, SqlErr>(
                rows(v.0@),
            ),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && first_rows(before(x.b@, scopev(x.scope@).len()), db) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(stores);
    hide(db_wf);
    hide(tabs_ok);
    hide(more_ok);
    hide(first_rows);
    hide(first_cost);
    hide(first_stage);
    let Ready { b, scope, tabs, more } = x;
    let n = scope.len();
    let ghost q = b@;
    let (begin, end, cols) = stages(b);
    let (begin, first) = before_exec(begin, n, Ghost(q));
    match first_exec(m, begin, &tabs, &more, Ghost(before(q, n as nat)), Ghost(db)) {
        Ok(ws) => Ok((ws, first, end, cols, scope)),
        Err(e) => Err(e),
    }
}

/// After the first pass, which gave `ws`. These go.
#[verifier::spinoff_prover]
fn rest_exec<M: OrderedMap>(m: &mut Meter<M>, ws: Pile<Row>, first: &Stage, end: Ending, args: Args, scope: &Vec<ScopeCol>, Ghost(q): Ghost<SQuery>, Ghost(
    db,
): Ghost<SDb>) -> (r: Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        first@ == first_stage(q),
        end.of(q),
        old(m).work().held >= ws@.len(),
    ensures
        !(r matches Err(DbErr::Store(_))) ==> final(m).view() == old(m).view(),
        !(r matches Err(DbErr::Store(_))) ==> ready(*final(m), db),
        final(m).base() == old(m).base(),
        ({
            let c = rest_cost(q, rows(ws@), args@, scopev(scope@), db);
            match r {
                Ok(v) => swapped(old(m).work(), final(m).work(), c, ws@.len(), v@.len()),
                Err(DbErr::Sql(_)) => swapped(old(m).work(), final(m).work(), c, ws@.len(), 0),
                Err(DbErr::Store(_)) => spent(old(m).work(), final(m).work(), c, 0, false),
            }
        }),
        ({
            let want = rest_rows(q, rows(ws@), args@, scopev(scope@), db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<Seq<SRow>, SqlErr>(rows(v@)),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<Seq<SRow>, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases args.subs, 1nat, 1nat,
{
    hide(stores);
    hide(db_wf);
    hide(first_stage);
    hide(collect);
    hide(acc_len);
    hide(after_widen);
    hide(end_cmps);
    hide(end_peak);
    hide(widen);
    hide(widen_cost);
    assert(rows(ws@).len() == ws@.len());
    let src = match widen_exec(m, ws, args, scope, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    match widened_exec(m, src, first, end, Ghost(q)) {
        Ok(r) => Ok(r),
        Err(e) => Err(DbErr::Sql(e)),
    }
}

/// The first pass keeps `k` rows, which go in what comes after it.
proof fn lemma_first_then(w0: Work, w1: Work, w2: Work, c: Cost, d: Cost, k: nat, n: nat)
    requires
        swapped(w0, w1, c, 0, k),
    ensures
        swapped(w1, w2, d, k, n) ==> spent(w0, w2, then(c, d), n, true),
        spent(w1, w2, d, 0, false) ==> spent(w0, w2, then(c, d), 0, false),
{
}

/// What `sub::each_rows` is once the first pass gave `ws`.
pub open spec fn rest_rows(q: SQuery, ws: Seq<SRow>, args: SArgs, sc: Scope, db: SDb) -> Acc {
    match widen(ws, args, sc, db) {
        Err(e) => Err(e),
        Ok(src) => after_widen(q, src),
    }
}

pub open spec fn rest_cost(q: SQuery, ws: Seq<SRow>, args: SArgs, sc: Scope, db: SDb) -> Cost {
    widened_cost(q, ws, widen(ws, args, sc, db), widen_cost(ws, args, sc, db))
}

/// To fold `same_db` where much else is known costs the solver a hundred times what this does.
proof fn lemma_same_db<M: OrderedMap>(a: Meter<M>, b: Meter<M>, db: SDb)
    requires
        ready(b, db),
        b.view() == a.view(),
    ensures
        same_db(a, b, db),
{
}

/// `lemma_each_rows`, when the first pass gives rows.
proof fn lemma_each_goes_on(q: SQuery, sc: Scope, args: SArgs, db: SDb, ws: Seq<SRow>)
    requires
        first_rows(before(q, sc.len()), db) == Ok::<Seq<SRow>, SqlErr>(ws),
    ensures
        each_rows(q, sc, args, db) == rest_rows(q, ws, args, sc, db),
        each_cost(q, sc, args, db) == then(first_cost(before(q, sc.len()), db), rest_cost(q, ws, args, sc, db)),
{
    hide(first_rows);
    hide(each_rows);
    hide(each_cost);
    hide(widen);
    hide(widen_cost);
    hide(after_widen);
    hide(before);
    hide(first_cost);
    hide(widened_cost);
    hide(then);
    lemma_each_rows(q, sc, args, db);
}

/// The same when it fails, or the store does in it.
proof fn lemma_each_fails(q: SQuery, sc: Scope, args: SArgs, db: SDb, w0: Work, w1: Work)
    ensures
        first_rows(before(q, sc.len()), db) matches Err(e) ==> each_rows(q, sc, args, db) == Err::<Seq<SRow>, SqlErr>(e) && (swapped(
            w0,
            w1,
            first_cost(before(q, sc.len()), db),
            0,
            0,
        ) ==> spent(w0, w1, each_cost(q, sc, args, db), 0, true)),
        spent(w0, w1, first_cost(before(q, sc.len()), db), 0, false) ==> spent(w0, w1, each_cost(q, sc, args, db), 0, false),
{
    hide(first_rows);
    hide(each_rows);
    hide(each_cost);
    hide(widen);
    hide(widen_cost);
    hide(after_widen);
    hide(before);
    hide(first_cost);
    hide(widened_cost);
    lemma_each_rows(q, sc, args, db);
}

/// `sub::each_rows`
#[verifier::spinoff_prover]
fn each_exec<M: OrderedMap>(m: &mut Meter<M>, x: Ready, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Vec<u8>>, Pile<Row>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        x.ok(db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            each_cost(x.b@, scopev(x.scope@), args@, db),
            if r is Ok { r->Ok_0.1@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && names(v.0@) == x.b@.names && each_rows(x.b@, scopev(x.scope@), args@, db) == Ok::<
                Seq<SRow>,
                SqlErr,
            >(rows(v.1@)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && each_rows(x.b@, scopev(x.scope@), args@, db) == Err::<
                Seq<SRow>,
                SqlErr,
            >(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 2nat, 0nat,
{
    hide(ready);
    hide(same_db);
    hide(Ready::ok);
    hide(broken);
    hide(names);
    hide(rows);
    hide(tables_of);
    hide(tab_tables);
    hide(tabs_ok);
    hide(more_ok);
    hide(first_rows);
    hide(first_cost);
    hide(first_stage);
    hide(collect);
    hide(acc_len);
    hide(after_widen);
    hide(end_cmps);
    hide(end_peak);
    hide(each_rows);
    hide(each_cost);
    hide(rest_rows);
    hide(rest_cost);
    hide(widen);
    hide(widened_cost);
    hide(before);
    hide(Ending::of);
    hide(swapped);
    hide(spent);
    hide(then);
    hide(widen_cost);
    let ghost sq = x.b@;
    let ghost sc = scopev(x.scope@);
    let ghost pre = before(sq, sc.len());
    let ghost w0 = m.work();
    let (ws, first, end, cols, scope) = match few_exec(m, x, Ghost(db)) {
        Ok(x) => x,
        Err(e) => {
            proof {
                lemma_each_fails(sq, sc, args@, db, w0, m.work());
            }
            return Err(e);
        },
    };
    let ghost w1 = m.work();
    let ghost k = ws@.len();
    let ghost was = rows(ws@);
    let r = rest_exec(m, ws, &first, end, args, &scope, Ghost(sq), Ghost(db));
    proof {
        lemma_each_goes_on(sq, sc, args@, db, was);
        let c = rest_cost(sq, was, args@, sc, db);
        lemma_first_then(w0, w1, m.work(), first_cost(pre, db), c, k, if r is Ok { r->Ok_0@.len() } else { 0 });
    }
    proof {
        if !(r matches Err(DbErr::Store(_))) {
            lemma_same_db(*old(m), *m, db);
        }
    }
    match r {
        Ok(r) => Ok((cols, r)),
        Err(e) => Err(e),
    }
}

pub open spec fn no_more(c: Cost, d: Cost) -> bool {
    c.reads <= d.reads && c.writes <= d.writes && c.cmps <= d.cmps && c.peak <= d.peak
}

proof fn lemma_widen_next(ws: Seq<SRow>, i: int, args: SArgs, sc: Scope, db: SDb)
    requires
        0 <= i < ws.len(),
    ensures
        ({
            let outer = args.outer.push(level(sc, ws[i]));
            &&& widen(ws.take(i + 1), args, sc, db) == match widen(ws.take(i), args, sc, db) {
                Err(e) => Err(e),
                Ok(a) => match sub_vals(args.subs, args.params, outer, db) {
                    Err(e) => Err(e),
                    Ok(v) => Ok(a.push(ws[i] + v)),
                },
            }
            &&& widen_cost(ws.take(i + 1), args, sc, db) == then(widen_cost(ws.take(i), args, sc, db), vals_cost(args.subs, args.params, outer, db))
        }),
        widen(ws.take(i + 1), args, sc, db) matches Err(e) ==> widen(ws, args, sc, db) == Err::<Seq<SRow>, SqlErr>(e),
        no_more(widen_cost(ws.take(i + 1), args, sc, db), widen_cost(ws, args, sc, db)),
    decreases ws.len() - i,
{
    assert(ws.take(i + 1).drop_last() =~= ws.take(i));
    assert(ws.take(i + 1).last() == ws[i]);
    if i + 1 < ws.len() {
        lemma_widen_next(ws, i + 1, args, sc, db);
    } else {
        assert(ws.take(i + 1) =~= ws);
    }
}

/// `sub::widen`. The rows `ws` go.
#[verifier::spinoff_prover]
fn widen_exec<M: OrderedMap>(m: &mut Meter<M>, ws: Pile<Row>, args: Args, sc: &Vec<ScopeCol>, Ghost(db): Ghost<SDb>) -> (r: Result<
    Pile<Row>,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        old(m).work().held >= ws@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let (a, b, c, n) = (old(m).work(), final(m).work(), widen_cost(rows(ws@), args@, scopev(sc@), db), ws@.len());
            &&& spent(a, b, c, 0, false)
            &&& r is Ok || r->Err_0 is Sql ==> {
                &&& b.held == a.held - n + if r is Ok { r->Ok_0@.len() } else { 0 }
                &&& a.peak <= b.peak <= most(a.peak, a.held + n + c.peak)
            }
        }),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && v@.len() == ws@.len() && widen(rows(ws@), args@, scopev(sc@), db) == Ok::<Seq<SRow>, SqlErr>(
                rows(v@),
            ),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && widen(rows(ws@), args@, scopev(sc@), db) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases args.subs, 1nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(sub_vals);
    hide(vals_cost);
    hide(widen);
    hide(widen_cost);
    hide(outerv);
    let ghost all = rows(ws@);
    let ghost s = scopev(sc@);
    let ghost w0 = m.work();
    let mut out: Pile<Row> = Pile::new();
    let mut i = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        assert(rows(out@) =~= Seq::empty());
        lemma_none_wide(args@, s, db);
    }
    while i < ws.len()
        invariant
            i <= ws@.len() == all.len(),
            all == rows(ws@),
            s == scopev(sc@),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            w0 == old(m).work(),
            w0.held >= ws@.len(),
            out@.len() == i,
            widen(all.take(i as int), args@, s, db) == Ok::<Seq<SRow>, SqlErr>(rows(out@)),
            ({
                let (b, c) = (m.work(), widen_cost(all.take(i as int), args@, s, db));
                &&& spent(w0, b, c, 0, false)
                &&& b.held == w0.held + i
                &&& w0.peak <= b.peak <= most(w0.peak, (w0.held + i + c.peak) as nat)
            }),
        decreases ws@.len() - i,
    {
        proof {
            assert(all[i as int] == vals(ws@[i as int]@));
            lemma_widen_next(all, i as int, args@, s, db);
        }
        let o = Outer { up: args.outer, scope: sc, row: ws.at(i) };
        assert(outerv(Some(&o)) == args@.outer.push(level(s, all[i as int]))) by {
            reveal_with_fuel(outerv, 2);
        }
        match vals_exec(m, args.subs, args.params, &o, Ghost(db)) {
            Err(e) => {
                if let DbErr::Sql(_) = e {
                    m.give(out.free());
                    m.give(ws.free());
                }
                return Err(e);
            },
            Ok(v) => {
                let mut v = v;
                let mut x = copy_row(ws.at(i));
                let ghost (a, b) = (vals(x@), vals(v@));
                x.append(&mut v);
                assert(vals(x@) =~= a + b);
                let ghost before = rows(out@);
                let Tracked(mut place) = m.take(Ghost(1));
                out.push(x, Tracked(&mut place));
                assert(rows(out@) =~= before.push(a + b));
            },
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    m.give(ws.free());
    Ok(out)
}

proof fn lemma_vals_next(subs: Seq<SSub>, i: int, params: Seq<SVal>, outer: Seq<SLevel>, db: SDb)
    requires
        0 <= i < subs.len(),
    ensures
        sub_vals(subs.take(i + 1), params, outer, db) == match sub_vals(subs.take(i), params, outer, db) {
            Err(e) => Err(e),
            Ok(v) => match sub_val(subs[i], params, outer, db) {
                Err(e) => Err(e),
                Ok(x) => Ok(v.push(x)),
            },
        },
        sub_vals(subs.take(i + 1), params, outer, db) matches Err(e) ==> sub_vals(subs, params, outer, db) == Err::<SRow, SqlErr>(e),
        vals_cost(subs.take(i + 1), params, outer, db) == then(vals_cost(subs.take(i), params, outer, db), val_cost(subs[i], params, outer, db)),
        no_more(vals_cost(subs.take(i + 1), params, outer, db), vals_cost(subs, params, outer, db)),
    decreases subs.len() - i,
{
    hide(sub_vals);
    hide(sub_val);
    hide(vals_cost);
    hide(val_cost);
    assert(subs.take(i + 1).drop_last() =~= subs.take(i));
    assert(subs.take(i + 1).last() == subs[i]);
    lemma_vals_last(subs.take(i + 1), params, outer, db);
    if i + 1 < subs.len() {
        lemma_vals_next(subs, i + 1, params, outer, db);
    } else {
        assert(subs.take(i + 1) =~= subs);
    }
}

/// `sub::sub_val`
#[verifier::spinoff_prover]
fn val_exec<M: OrderedMap>(m: &mut Meter<M>, s: &Sub, params: &Vec<Value>, o: &Outer, Ghost(db): Ghost<SDb>) -> (r: Result<Value, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            val_cost(s@, vals(params@), outerv(Some(o)), db),
            0,
            !(r matches Err(DbErr::Store(_))),
        ),
        ({
            let want = sub_val(s@, vals(params@), outerv(Some(o)), db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<SVal, SqlErr>(v@),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<SVal, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases s, 0nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(comp_rows);
    hide(comp_cost);
    hide(outerv);
    hide(one_val);
    hide(sub_val);
    hide(val_cost);
    proof {
        lemma_each(*s);
        lemma_sub_val(s@, vals(params@), outerv(Some(o)), db);
    }
    match s {
        Sub::Known { .. } => Ok(Val::Null),
        Sub::Each { of, q, subs } => {
            if matches!(of, Use::List) {
                return Ok(Val::Null);
            }
            let args = Args { params, subs, outer: Some(o) };
            assert(args@ == SArgs { params: vals(params@), subs: subsv(subs@), outer: outerv(Some(o)) });
            let g = match comp_rows_exec(m, q, Some(*of), args, Ghost(db)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            assert(rows(g.rows@).len() == g.rows@.len());
            let v = one_val_exec(*of, g.rows.all());
            m.give(g.rows.free());
            match v {
                Ok(v) => Ok(v),
                Err(e) => Err(DbErr::Sql(e)),
            }
        },
    }
}

/// `sub::sub_vals`
#[verifier::spinoff_prover]
fn vals_exec<M: OrderedMap>(m: &mut Meter<M>, subs: &Vec<Sub>, params: &Vec<Value>, o: &Outer, Ghost(db): Ghost<SDb>) -> (r: Result<
    Row,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            vals_cost(subsv(subs@), vals(params@), outerv(Some(o)), db),
            0,
            !(r matches Err(DbErr::Store(_))),
        ),
        ({
            let want = sub_vals(subsv(subs@), vals(params@), outerv(Some(o)), db);
            match r {
                Ok(v) => same_db(*old(m), *final(m), db) && want == Ok::<SRow, SqlErr>(vals(v@)),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<SRow, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
    decreases subs, 0nat, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(sub_vals);
    hide(sub_val);
    hide(vals_cost);
    hide(val_cost);
    hide(outerv);
    let ghost all = subsv(subs@);
    let ghost ps = vals(params@);
    let ghost outer = outerv(Some(o));
    let mut out: Row = Vec::with_capacity(subs.len());
    let mut i = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        assert(vals(out@) =~= Seq::empty());
        lemma_none(ps, outer, 0, db);
    }
    while i < subs.len()
        invariant
            i <= subs@.len(),
            all == subsv(subs@),
            ps == vals(params@),
            outer == outerv(Some(o)),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            sub_vals(all.take(i as int), ps, outer, db) == Ok::<SRow, SqlErr>(vals(out@)),
            spent(old(m).work(), m.work(), vals_cost(all.take(i as int), ps, outer, db), 0, true),
        decreases subs@.len() - i,
    {
        let ghost sofar = vals(out@);
        proof {
            assert(all[i as int] == subs@[i as int]@);
            lemma_vals_next(all, i as int, ps, outer, db);
        }
        let v = match val_exec(m, &subs[i], params, o, Ghost(db)) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        out.push(v);
        assert(vals(out@) =~= sofar.push(v@));
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    Ok(out)
}

/// `sub::one_val`
fn one_val_exec(of: Use, rs: &Vec<Row>) -> (r: Result<Value, SqlErr>)
    ensures
        match r {
            Ok(v) => one_val(of, rows(rs@)) == Ok::<SVal, SqlErr>(v@),
            Err(e) => one_val(of, rows(rs@)) == Err::<SVal, SqlErr>(e),
        },
{
    if matches!(of, Use::Exists) {
        Ok(Val::Bool(rs.len() > 0))
    } else if rs.len() == 0 {
        Ok(Val::Null)
    } else if rs.len() > 1 {
        Err(SqlErr::WrongCount)
    } else {
        assert(rows(rs@)[0] == vals(rs@[0]@));
        Ok(if rs[0].len() > 0 { rs[0][0].copy() } else { Val::Null })
    }
}

// ---- before the statement ----

/// `sub::ready_sub`, with the places of its values. `own` has those already.
#[verifier::spinoff_prover]
fn ready_exec<'a, M: OrderedMap>(m: &mut Meter<M>, s: &'a SubQ, own: Vec<Sub<'a>>, Tracked(places): Tracked<Room>, params: &Vec<Value>, Ghost(db): Ghost<
    SDb,
>) -> (r: Result<(Sub<'a>, Tracked<Room>), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        places.n() == vals_held(subsv(own@)),
        places.n() <= old(m).work().held,
    ensures
        final(m).base() == old(m).base(),
        ({
            let (a, b, c, h) = (old(m).work(), final(m).work(), ready_cost(s@, subsv(own@), vals(params@), db), vals_held(subsv(own@)));
            let n = if r is Ok { sub_held(r->Ok_0.0@) } else { 0 };
            &&& spent(a, b, c, 0, false)
            &&& r is Ok || r->Err_0 is Sql ==> b.held == a.held - h + n && a.peak <= b.peak <= most(a.peak, a.held + n + c.peak)
        }),
        ({
            let want = ready_sub(s@, subsv(own@), vals(params@), db);
            match r {
                Ok((v, room)) => same_db(*old(m), *final(m), db) && want == Ok::<SSub, SqlErr>(v@) && room@.n() == sub_held(v@),
                Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && want == Err::<SSub, SqlErr>(e),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(stores);
    hide(db_wf);
    hide(bind_comp);
    hide(comp_reads);
    hide(each_rows);
    hide(each_cost);
    hide(run_query);
    hide(query_cost);
    hide(comp_rows);
    hide(comp_cost);
    hide(vals_held);
    hide(sub_held);
    let ghost w0 = m.work();
    let ghost n = comp_reads(s.q@, subsv(own@));
    proof {
        lemma_subq(*s);
    }
    let args = Args { params, subs: &own, outer: None };
    assert(args@ == top_args(vals(params@), subsv(own@)));
    proof {
        lemma_comp(s.q@, Some(s.of), args@, db);
    }
    let g = match bind_comp_exec(m, &s.q, args, Ghost(db)) {
        Ok(x) => bound_comp_exec(m, x, &s.q, Some(s.of), args, Ghost(w0), Ghost(db)),
        Err(DbErr::Sql(SqlErr::NoSuchColumn)) => {
            let v = Sub::Each { of: s.of, q: &s.q, subs: own };
            proof {
                lemma_each(v);
                lemma_held(Seq::empty(), v@);
            }
            return Ok((v, Tracked(places)));
        },
        Err(e) => Err(e),
    };
    match g {
        Ok(g) => {
            m.give(Tracked(places));
            assert(rows(g.rows@).len() == g.rows@.len());
            let mut t = Tally::new();
            let (vals, room) = first_vals_exec(&mut t, g.rows);
            m.compared(Ghost(t.n()));
            let v = Sub::Known { width: g.width, ty: g.ty, vals };
            proof {
                lemma_held(Seq::empty(), v@);
            }
            Ok((v, room))
        },
        Err(DbErr::Sql(e)) => {
            m.give(Tracked(places));
            Err(DbErr::Sql(e))
        },
        Err(e) => Err(e),
    }
}

proof fn lemma_known(s: SSubQ, params: Seq<SVal>, db: SDb)
    ensures
        known_sub(s, params, db) == match known_subs(s.subs, params, db) {
            Err(e) => Err(e),
            Ok(own) => ready_sub(s, own, params, db),
        },
        ({
            let c = knowns_cost(s.subs, params, db);
            match known_subs(s.subs, params, db) {
                Err(_) => known_cost(s, params, db) == c,
                Ok(own) => {
                    let d = ready_cost(s, own, params, db);
                    let n = match ready_sub(s, own, params, db) {
                        Ok(k) => sub_held(k),
                        Err(_) => 0,
                    };
                    known_cost(s, params, db) == then(c, Cost { peak: vals_held(own) + n + d.peak, ..d })
                },
            }
        }),
{
    hide(ready_sub);
    hide(ready_cost);
}

/// `sub::known_sub`, with the places of its values.
#[verifier::spinoff_prover]
fn known_exec<'a, M: OrderedMap>(m: &mut Meter<M>, s: &'a SubQ, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Sub<'a>, Tracked<Room>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), known_cost(s@, vals(params@), db), 0, false),
        r is Ok || r->Err_0 is Sql ==> holds(
            old(m).work(),
            final(m).work(),
            known_cost(s@, vals(params@), db),
            if r is Ok { sub_held(r->Ok_0.0@) } else { 0 },
        ),
        match r {
            Ok((v, room)) => same_db(*old(m), *final(m), db) && known_sub(s@, vals(params@), db) == Ok::<SSub, SqlErr>(v@) && room@.n() == sub_held(
                v@,
            ),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && known_sub(s@, vals(params@), db) == Err::<SSub, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases s, 1nat,
{
    hide(stores);
    hide(db_wf);
    hide(known_sub);
    hide(known_cost);
    hide(ready_sub);
    hide(ready_cost);
    hide(knowns_cost);
    hide(known_subs);
    hide(vals_held);
    hide(sub_held);
    proof {
        lemma_subq(*s);
        lemma_known(s@, vals(params@), db);
    }
    let (own, places) = match knowns_exec(m, &s.subs, params, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    ready_exec(m, s, own, places, params, Ghost(db))
}

/// Memory between `a` and `b`, when `c.peak` counts the `n` places that are kept.
pub open spec fn holds(a: Work, b: Work, c: Cost, n: nat) -> bool {
    b.held == a.held + n && a.peak <= b.peak <= most(a.peak, a.held + c.peak)
}

/// One subquery more, which cost `d`, when `h` values are held.
proof fn lemma_holds_next(w0: Work, w1: Work, w2: Work, c: Cost, d: Cost, h: nat, n: nat, ok: bool)
    requires
        spent(w0, w1, c, 0, false),
        holds(w0, w1, c, h),
        spent(w1, w2, d, 0, false),
        ok ==> holds(w1, w2, d, n),
    ensures
        spent(w0, w2, then(c, Cost { peak: h + d.peak, ..d }), 0, false),
        ok ==> holds(w0, w2, then(c, Cost { peak: h + d.peak, ..d }), h + n),
{
}

proof fn lemma_spent_less(w0: Work, w1: Work, c: Cost, e: Cost)
    requires
        no_more(c, e),
        spent(w0, w1, c, 0, false),
    ensures
        spent(w0, w1, e, 0, false),
{
}

proof fn lemma_holds_less(w0: Work, w1: Work, w2: Work, c: Cost, h: nat, e: Cost)
    requires
        no_more(c, e),
        holds(w0, w1, c, h),
        spent(w0, w1, c, 0, false),
        w2 == (Work { held: (w1.held - h) as nat, ..w1 }),
    ensures
        holds(w0, w2, e, 0),
        spent(w0, w2, e, 0, false),
{
}

/// The first `i` subqueries have been run since `w0`, and gave `v`, of which the values take `n` places.
spec fn known_so_far(w: Seq<SSubQ>, i: int, ps: Seq<SVal>, db: SDb, w0: Work, w1: Work, v: Seq<SSub>, n: nat) -> bool {
    &&& known_subs(w.take(i), ps, db) == Ok::<Seq<SSub>, SqlErr>(v)
    &&& n == vals_held(v)
    &&& spent(w0, w1, knowns_cost(w.take(i), ps, db), 0, false)
    &&& holds(w0, w1, knowns_cost(w.take(i), ps, db), n)
}

/// The `i`-th subquery, after those that gave `out`.
#[verifier::spinoff_prover]
fn next_known_exec<'a, M: OrderedMap>(
    m: &mut Meter<M>,
    subs: &'a Vec<SubQ>,
    i: usize,
    out: Vec<Sub<'a>>,
    Tracked(places): Tracked<Room>,
    params: &Vec<Value>,
    Ghost(w0): Ghost<Work>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(Vec<Sub<'a>>, Tracked<Room>), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        i < subs@.len(),
        known_so_far(subqs(subs@), i as int, vals(params@), db, w0, old(m).work(), subsv(out@), places.n()),
    ensures
        final(m).base() == old(m).base(),
        match r {
            Ok((v, room)) => same_db(*old(m), *final(m), db) && known_so_far(
                subqs(subs@),
                i + 1,
                vals(params@),
                db,
                w0,
                final(m).work(),
                subsv(v@),
                room@.n(),
            ),
            Err(DbErr::Sql(e)) => {
                let c = knowns_cost(subqs(subs@), vals(params@), db);
                &&& same_db(*old(m), *final(m), db)
                &&& known_subs(subqs(subs@), vals(params@), db) == Err::<Seq<SSub>, SqlErr>(e)
                &&& holds(w0, final(m).work(), c, 0)
                &&& spent(w0, final(m).work(), c, 0, false)
            },
            Err(DbErr::Store(_)) => broken(*final(m)) && spent(
                w0,
                final(m).work(),
                knowns_cost(subqs(subs@), vals(params@), db),
                0,
                false,
            ),
        },
    decreases subs@[i as int], 2nat,
{
    hide(stores);
    hide(db_wf);
    hide(known_sub);
    hide(known_cost);
    hide(known_subs);
    hide(knowns_cost);
    hide(sub_held);
    hide(vals_held);
    hide(then);
    hide(no_more);
    let tracked mut places = places;
    let ghost (w, ps) = (subqs(subs@), vals(params@));
    let ghost w1 = m.work();
    let ghost (c, d, h) = (knowns_cost(w.take(i as int), ps, db), known_cost(w[i as int], ps, db), vals_held(subsv(out@)));
    let ghost e = then(c, Cost { peak: h + d.peak, ..d });
    let ghost before = subsv(out@);
    proof {
        assert(w[i as int] == subs@[i as int]@);
        lemma_knowns_next(w, i as int, ps, db);
    }
    match known_exec(m, &subs[i], params, Ghost(db)) {
        Err(x) => {
            let ghost w2 = m.work();
            proof {
                lemma_holds_next(w0, w1, w2, c, d, h, 0, x is Sql);
                lemma_spent_less(w0, w2, e, knowns_cost(w, ps, db));
            }
            if let DbErr::Sql(_) = x {
                m.give(Tracked(places));
                proof {
                    lemma_holds_less(w0, w2, m.work(), e, h, knowns_cost(w, ps, db));
                }
            }
            Err(x)
        },
        Ok((v, room)) => {
            proof {
                lemma_holds_next(w0, w1, m.work(), c, d, h, sub_held(v@), true);
            }
            let Tracked(room) = room;
            proof {
                places.join(room);
            }
            let mut out = out;
            out.push(v);
            proof {
                assert(subsv(out@) =~= before.push(v@));
                lemma_held(before, v@);
            }
            Ok((out, Tracked(places)))
        },
    }
}

/// `sub::known_subs`, with the places of the values.
#[verifier::spinoff_prover]
pub fn knowns_exec<'a, M: OrderedMap>(m: &mut Meter<M>, subs: &'a Vec<SubQ>, params: &Vec<Value>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Vec<Sub<'a>>, Tracked<Room>),
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), knowns_cost(subqs(subs@), vals(params@), db), 0, false),
        r is Ok || r->Err_0 is Sql ==> holds(
            old(m).work(),
            final(m).work(),
            knowns_cost(subqs(subs@), vals(params@), db),
            if r is Ok { vals_held(subsv(r->Ok_0.0@)) } else { 0 },
        ),
        match r {
            Ok((v, room)) => same_db(*old(m), *final(m), db) && known_subs(subqs(subs@), vals(params@), db) == Ok::<Seq<SSub>, SqlErr>(subsv(v@))
                && room@.n() == vals_held(subsv(v@)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && known_subs(subqs(subs@), vals(params@), db) == Err::<Seq<SSub>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
    decreases subs, 0nat,
{
    hide(stores);
    hide(db_wf);
    hide(known_subs);
    hide(knowns_cost);
    hide(vals_held);
    hide(known_so_far);
    let ghost w = subqs(subs@);
    let ghost ps = vals(params@);
    let ghost w0 = m.work();
    let mut out: Vec<Sub> = Vec::new();
    let tracked mut places = Room::none();
    let mut i = 0;
    proof {
        assert(w.take(0) =~= Seq::empty());
        assert(subsv(out@) =~= Seq::empty());
        lemma_none_known(ps, db);
        lemma_held(Seq::empty(), arbitrary());
        assert(known_so_far(w, 0, ps, db, w0, w0, subsv(out@), places.n())) by {
            reveal(known_so_far);
        }
    }
    while i < subs.len()
        invariant
            i <= subs@.len(),
            w == subqs(subs@),
            ps == vals(params@),
            w0 == old(m).work(),
            ready(*m, db),
            m.base() == old(m).base(),
            m.view() == old(m).view(),
            known_so_far(w, i as int, ps, db, w0, m.work(), subsv(out@), places.n()),
        decreases subs@.len() - i,
    {
        let (v, Tracked(room)) = match next_known_exec(m, subs, i, out, Tracked(places), params, Ghost(w0), Ghost(db)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        out = v;
        proof {
            places = room;
        }
        i += 1;
    }
    proof {
        assert(w.take(i as int) =~= w);
        reveal(known_so_far);
    }
    Ok((out, Tracked(places)))
}

proof fn lemma_knowns_next(w: Seq<SSubQ>, i: int, ps: Seq<SVal>, db: SDb)
    requires
        0 <= i < w.len(),
    ensures
        known_subs(w.take(i + 1), ps, db) == match known_subs(w.take(i), ps, db) {
            Err(e) => Err(e),
            Ok(v) => match known_sub(w[i], ps, db) {
                Err(e) => Err(e),
                Ok(s) => Ok(v.push(s)),
            },
        },
        known_subs(w.take(i + 1), ps, db) is Err ==> known_subs(w, ps, db) == known_subs(w.take(i + 1), ps, db),
        known_subs(w.take(i), ps, db) matches Ok(v) ==> {
            let d = known_cost(w[i], ps, db);
            knowns_cost(w.take(i + 1), ps, db) == then(knowns_cost(w.take(i), ps, db), Cost { peak: vals_held(v) + d.peak, ..d })
        },
        known_subs(w.take(i), ps, db) is Err ==> knowns_cost(w.take(i + 1), ps, db) == knowns_cost(w.take(i), ps, db),
        no_more(knowns_cost(w.take(i + 1), ps, db), knowns_cost(w, ps, db)),
    decreases w.len() - i,
{
    hide(known_subs);
    hide(known_sub);
    hide(knowns_cost);
    hide(known_cost);
    hide(vals_held);
    assert(w.take(i + 1).drop_last() =~= w.take(i));
    assert(w.take(i + 1).last() == w[i]);
    lemma_known_last(w.take(i + 1), ps, db);
    if i + 1 < w.len() {
        lemma_knowns_next(w, i + 1, ps, db);
    } else {
        assert(w.take(i + 1) =~= w);
    }
}

} // verus!
