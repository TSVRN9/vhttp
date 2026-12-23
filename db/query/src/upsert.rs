//! `INSERT .. ON CONFLICT`, proved equal to `sem::upsert_sem`. The proposed rows are put in one by one. `excluded.c` is a constant
//! once the row is known: it is bound as a column of a query around (`sem::beside`), so DO UPDATE is an UPDATE with one more
//! condition. What each row did is noted (`Done`), and undone last first if a later one fails.
use crate::ast::*;
#[cfg(verus_only)]
use crate::bind::*;
use crate::eval::*;
#[cfg(verus_only)]
use crate::cases::*;
use crate::change::*;
#[cfg(verus_only)]
use crate::cost::*;
use crate::dml::*;
#[cfg(verus_only)]
use crate::entries::*;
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
use crate::scan::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
use crate::stage::*;
use crate::store::*;
#[cfg(verus_only)]
use crate::sub::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

// ---- ON CONFLICT is bound ----

pub fn same_cols_exec(a: &Vec<usize>, b: &Vec<usize>) -> (r: bool)
    ensures
        r == same_cols(a@, b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> b@.contains(#[trigger] a@[j]),
        decreases a@.len() - i,
    {
        let p = pos_of_exec(b, a[i]);
        proof {
            lemma_pos_in(b@, a@[i as int]);
        }
        if p >= b.len() {
            assert(!b@.contains(a@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

proof fn lemma_pos_in(s: Seq<usize>, x: usize)
    ensures
        pos_of(s, x) < s.len() <==> s.contains(x),
        pos_of(s, x) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.skip(1);
        lemma_pos_in(d, x);
        if d.contains(x) {
            let i = choose|i: int| 0 <= i < d.len() && d[i] == x;
            assert(s[i + 1] == x);
        }
        if s.contains(x) && s[0] != x {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(d[i - 1] == x);
        }
    }
}

fn unique_cols_exec(sc: &Schema, cs: &Vec<usize>) -> (r: bool)
    ensures
        r == unique_cols(sc@, cs@),
{
    hide(same_cols);
    if same_cols_exec(cs, &sc.pk) {
        return true;
    }
    let mut i = 0;
    while i < sc.idx.len()
        invariant
            i <= sc.idx@.len(),
            !same_cols(cs@, sc@.pk),
            forall|k: int| 0 <= k < i ==> !((#[trigger] sc@.idx[k]).uniq && same_cols(cs@, sc@.idx[k].cols)),
        decreases sc.idx@.len() - i,
    {
        assert(sc@.idx[i as int] == sc.idx@[i as int]@);
        if sc.idx[i].uniq && same_cols_exec(cs, &sc.idx[i].cols) {
            return true;
        }
        i += 1;
    }
    false
}

/// The columns of the table by the name `excluded`.
fn excluded_scope(sc: &Schema) -> (r: Vec<ScopeCol>)
    ensures
        scopev(r@) == scope_of(excluded_name(), sc@.cols),
{
    let mut scope: Vec<ScopeCol> = Vec::new();
    let ex = copy_bytes(b"excluded");
    push_scope(&mut scope, &ex, &sc.cols);
    assert(scopev(scope@) =~= scope_of(excluded_name(), sc@.cols));
    scope
}

/// `sem::agrees`
fn agrees_exec<'a>(cs: &Vec<usize>, r: &Row) -> (e: XExpr<'a>)
    ensures
        rv(e) == agrees(cs@, vals(r@)),
{
    let ghost w = vals(r@);
    let mut e: XExpr = RExpr::Lit(Val::Bool(true));
    let mut i = 0;
    assert(cs@.take(0) =~= Seq::empty());
    while i < cs.len()
        invariant
            i <= cs@.len(),
            w == vals(r@),
            rv(e) == agrees(cs@.take(i as int), w),
        decreases cs@.len() - i,
    {
        let c = cs[i];
        let v = if c < r.len() {
            r[c].copy()
        } else {
            Val::Null
        };
        assert(v@ == cell(w, c as int));
        assert(cs@.take(i + 1).drop_last() =~= cs@.take(i as int));
        assert(cs@.take(i + 1).last() == c);
        let q: XExpr = RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(v)));
        assert(rv(q) == RExpr::<Seq<u8>, Seq<SVal>>::Bin(BinOp::Eq, Box::new(RExpr::Col(c)), Box::new(RExpr::Lit(cell(w, c as int))))) by {
            reveal_with_fuel(rv, 3);
        }
        let ghost was = rv(e);
        e = RExpr::Bin(BinOp::And, Box::new(e), Box::new(q));
        assert(rv(e) == RExpr::<Seq<u8>, Seq<SVal>>::Bin(BinOp::And, Box::new(was), Box::new(rv(q))));
        i += 1;
    }
    assert(cs@.take(i as int) =~= cs@);
    e
}

/// `sem::bind_on`
pub fn bind_on_exec(sc: &Schema, name: &Vec<u8>, on: &OnConflict, args: Args, Ghost(t): Ghost<STable>) -> (r: Result<Option<Vec<usize>>, SqlErr>)
    requires
        t.schema == sc@,
    ensures
        match r {
            Ok(o) => bind_on(t, name@, on@, args@) == Ok::<Option<Seq<usize>>, SqlErr>(colsof(o)),
            Err(e) => bind_on(t, name@, on@, args@) == Err::<Option<Seq<usize>>, SqlErr>(e),
        },
{
    proof {
        reveal(bind_on);
    }
    assert(names(on.cols@).len() == on.cols@.len());
    if on.cols.len() == 0 {
        return match &on.act {
            OnAct::Nothing => Ok(None),
            _ => Err(SqlErr::NoSuchIndex),
        };
    }
    let mut own: Vec<ScopeCol> = Vec::new();
    push_scope(&mut own, name, &sc.cols);
    assert(scopev(own@) =~= scope_of(name@, colsv(sc.cols@)));
    let ns = name_refs(&on.cols);
    let cs = bind_cols_exec(&own, &ns)?;
    if !unique_cols_exec(sc, &cs) {
        return Err(SqlErr::NoSuchIndex);
    }
    if let OnAct::Update { sets, wher } = &on.act {
        let scope = excluded_scope(sc);
        let row = nulls_exec(sc.cols.len());
        assert(vals(row@) =~= Seq::new(sc@.cols.len(), |i: int| Val::Null));
        let o = Outer { up: args.outer, scope: &scope, row: &row };
        let a = Args { params: args.params, subs: args.subs, outer: Some(&o) };
        assert(a@ == beside(args@, sc@, vals(row@))) by {
            reveal_with_fuel(outerv, 2);
        }
        if let Err(e) = bind_update_exec(sc, name, sets, wher, a, Ghost(t)) {
            return Err(e);
        }
    }
    Ok(Some(cs))
}

pub open spec fn colsof(o: Option<Vec<usize>>) -> Option<Seq<usize>> {
    match o {
        None => None,
        Some(v) => Some(v@),
    }
}

// ---- what a row did ----

/// What a proposed row did to the table.
pub enum Done {
    Nothing,
    /// It was put in.
    Put,
    /// The rows `gone` were replaced by `new`; `base` are the others.
    Swap { new: Pile<Row>, gone: Pile<Row>, base: Ghost<Seq<SRow>> },
}

pub open spec fn held_by(d: Done) -> nat {
    match d {
        Done::Swap { new, gone, .. } => new@.len() + gone@.len(),
        _ => 0,
    }
}

/// The rows that it replaced.
pub open spec fn gone_of(d: Done) -> Seq<SRow> {
    match d {
        Done::Swap { gone, .. } => rows(gone@),
        _ => Seq::empty(),
    }
}

/// The rows that the proposed row `r` put in.
pub open spec fn wrote_of(d: Done, r: SRow) -> Seq<SRow> {
    match d {
        Done::Nothing => Seq::empty(),
        Done::Put => seq![r],
        Done::Swap { new, .. } => rows(new@),
    }
}

/// How many rows it put in.
pub open spec fn put_by(d: Done) -> nat {
    match d {
        Done::Nothing => 0,
        Done::Put => 1,
        Done::Swap { new, .. } => new@.len(),
    }
}

/// The row `r` made the rows `a` of the table into `b`.
pub open spec fn did(sc: SSchema, a: Seq<SRow>, b: Seq<SRow>, r: SRow, d: Done) -> bool {
    match d {
        Done::Nothing => a == b,
        Done::Put => row_ok(sc, r) && !taken(sc, a, r) && b == insert_key(sc, a, r),
        Done::Swap { new, gone, base } => {
            &&& table_wf(tbl(sc, base@))
            &&& wide(new@, sc.cols.len()) && wide(gone@, sc.cols.len())
            &&& fresh(sc, base@, rows(new@)) && fresh(sc, base@, rows(gone@))
            &&& a == grow(sc, base@, rows(gone@)) && b == grow(sc, base@, rows(new@))
        },
    }
}

/// Undoes what the row `r` did.
#[verifier::spinoff_prover]
fn undo_one<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, r: &Row, d: &Done, Ghost(a): Ghost<Seq<SRow>>, Ghost(b): Ghost<Seq<SRow>>, Ghost(n): Ghost<
    Name,
>, Ghost(db): Ghost<SDb>) -> (x: Result<(), M::Error>)
    requires
        ready(*old(m), with_rows(db, n, b)),
        at_table(db, n, sc@, hd@),
        table_wf(tbl(sc@, a)),
        r@.len() == sc@.cols.len(),
        did(sc@, a, b, vals(r@), *d),
    ensures
        spent(old(m).work(), final(m).work(), move_cost(sc@, 1 + held_by(*d)), 0, x is Ok),
        final(m).base() == old(m).base(),
        match x {
            Ok(_) => ready(*final(m), with_rows(db, n, a)),
            Err(_) => broken(*final(m)),
        },
{
    let ghost e = 1 + sc@.idx.len();
    let ghost g = sc@.idx.len();
    proof {
        lemma_mul_step(0, e);
        lemma_mul_step(0, g);
        lemma_mul_up(1, 1 + held_by(*d), e);
        lemma_mul_up(1, 1 + held_by(*d), g);
    }
    match d {
        Done::Nothing => Ok(()),
        Done::Put => {
            assert(!has_key(sc@, a, key_of(sc@, vals(r@)))) by {
                reveal(taken);
            }
            del_one(m, hd, sc, r, Ghost(n), Ghost(db), Ghost(a))
        },
        Done::Swap { new, gone, base: _base } => {
            proof {
                let (i, j) = (new@.len(), gone@.len());
                assert((1 + i + j) * e == e + i * e + j * e) by (nonlinear_arith);
                assert((1 + i + j) * g == g + i * g + j * g) by (nonlinear_arith);
                assert(i * e >= 0 && j * e >= 0 && i * g >= 0 && j * g >= 0) by (nonlinear_arith);
                assert(rows(new@).take(new@.len() as int) =~= rows(new@));
            }
            del_rows(m, hd, sc, new.all(), new.len(), Ghost(n), Ghost(db), Ghost(_base@))?;
            put_rows(m, hd, sc, gone.all(), Ghost(n), Ghost(db), Ghost(_base@))
        },
    }
}

// ---- one row ----

/// `sem::matching`, if some row does.
#[verifier::spinoff_prover]
fn finds<M: OrderedMap>(m: &mut Meter<M>, tabs: &Vec<Tab>, k: XExpr, Ghost(db): Ghost<SDb>) -> (r: Result<bool, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tabs@.len() == 1,
    ensures
        final(m).base() == old(m).base(),
        spent(old(m).work(), final(m).work(), find_cost(db[tabs@[0].name@], rv(k)), 0, !(r matches Err(DbErr::Store(_)))),
        match r {
            Ok(b) => same_db(*old(m), *final(m), db) && (matching(rv(k), db[tabs@[0].name@].rows) matches Ok(v) && b == (v.len() > 0)),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && matching(rv(k), db[tabs@[0].name@].rows) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect);
    hide(collect_cost);
    hide(kept_of);
    hide(given);
    hide(hits);
    let none: Vec<XExpr> = Vec::new();
    assert(rvs(none@) =~= Seq::empty());
    match pick(m, tabs, k, none, Ghost(db)) {
        Err(e) => Err(e),
        Ok((new, old)) => {
            let b = new.len() > 0;
            m.give(old.free());
            m.give(new.free());
            Ok(b)
        },
    }
}

/// `sem::run_update` for the rows that `pred` picks.
#[verifier::spinoff_prover]
fn swap_rows<M: OrderedMap>(m: &mut Meter<M>, tabs: &Vec<Tab>, pred: XExpr, out: Vec<XExpr>, Ghost(n): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r:
    Result<Done, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tabs_ok(tabs@, db),
        tabs@.len() == 1,
        tabs@[0].name@ == n,
        at_table(db, n, tabs@[0].schema@, tabs@[0].head@),
        table_wf(db[n]),
        out@.len() == db[n].schema.cols.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let k = 2 * given(pick_stage(rv(pred), rvs(out@), db[n].schema.cols.len()), seq![db[n]]);
            &&& r matches Ok(d) ==> held_by(d) == k
            &&& spent(
                old(m).work(),
                final(m).work(),
                update_cost(db[n], rv(pred), rvs(out@)),
                if r is Ok { k } else { 0 },
                !(r matches Err(DbErr::Store(_))),
            )
        }),
        match r {
            Ok(d) => run_update(db[n], rv(pred), rvs(out@)) matches Ok((rs, k)) && ready(*final(m), with_rows(db, n, rs)) && did(
                db[n].schema,
                db[n].rows,
                rs,
                Seq::empty(),
                d,
            ) && (d matches Done::Swap { new, .. } && new@.len() == k && collect(
                SStage { pred: rv(pred), out: rvs(out@), cap: None },
                db[n].rows,
            ) == Ok::<Seq<SRow>, SqlErr>(rows(new@))) && gone_of(d) == hits(rv(pred), db[n].rows) && put_by(d) == gone_of(d).len(),
            Err(DbErr::Sql(e)) => run_update(db[n], rv(pred), rvs(out@)) == Err::<(Seq<SRow>, nat), SqlErr>(e) && ready(*final(m), db),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect);
    hide(collect_cost);
    hide(update_cost);
    hide(hits);
    hide(insert_all);
    hide(fresh);
    hide(grow);
    let ghost p = rv(pred);
    let ghost o = rvs(out@);
    let ghost t = db[n];
    let ghost sc = t.schema;
    let ghost b1 = m.work();
    let still = quiet_exec(&tabs[0].schema, &out);
    let r = pick(m, tabs, pred, out, Ghost(db));
    let ghost b2 = m.work();
    // the bills are for a statement that first read its schema
    let ghost c1 = Work { reads: b1.reads + 1, ..b1 };
    let ghost c2 = Work { reads: b2.reads + 1, ..b2 };
    let (new, gone) = match r {
        Ok(x) => x,
        Err(e) => {
            proof {
                lemma_pick_fails(b1, c1, c2, t, p, o, e is Sql);
            }
            return Err(e);
        },
    };
    let ghost base = kept(p, t.rows);
    proof {
        assert(t == tbl(sc, t.rows));
        lemma_split(sc, t.rows, p);
        assert(rows(new@).len() == new@.len());
        lemma_rows_wide(t);
        lemma_picked_made(p, o, t.rows);
    }
    let r = become_new(m, &tabs[0].head, &tabs[0].schema, gone.all(), new.all(), still, Ghost(o), Ghost(base), Ghost(n), Ghost(db));
    let ghost b3 = m.work();
    proof {
        lemma_update_bill(b1, c1, c2, Work { reads: b3.reads + 1, ..b3 }, t, p, o, new@.len(), !(r matches Err(DbErr::Store(_))));
    }
    match r {
        Err(DbErr::Store(e)) => Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            m.give(gone.free());
            m.give(new.free());
            Err(DbErr::Sql(e))
        },
        Ok(_) => {
            proof {
                let w = rows(new@);
                assert(w.take(0) =~= Seq::empty());
                assert(w.skip(0) =~= w);
                assert(fresh(sc, base, w.take(0)) && grow(sc, base, w.take(0)) == base) by {
                    reveal(fresh);
                    reveal(grow);
                }
                assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j]).len() == sc.cols.len() by {
                    assert(new@[j]@.len() == sc.cols.len());
                }
                lemma_insert_all_grow(sc, base, w, 0);
            }
            Ok(Done::Swap { new, gone, base: Ghost(base) })
        },
    }
}

/// `sem::up_step`
#[verifier::spinoff_prover]
fn up_one<M: OrderedMap>(
    m: &mut Meter<M>,
    tabs: &Vec<Tab>,
    name: &Vec<u8>,
    scope: &Vec<ScopeCol>,
    r: &Row,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(cur): Ghost<Seq<SRow>>,
    Ghost(db): Ghost<SDb>,
) -> (x: Result<(Done, bool), DbErr<M::Error>>)
    requires
        ready(*old(m), with_rows(db, name@, cur)),
        tabs@.len() == 1,
        tabs@[0].name@ == name@,
        at_table(db, name@, tabs@[0].schema@, tabs@[0].head@),
        table_wf(tbl(tabs@[0].schema@, cur)),
        name@.len() <= MAX_NAME,
        r@.len() == tabs@[0].schema@.cols.len(),
        scopev(scope@) == scope_of(excluded_name(), tabs@[0].schema@.cols),
    ensures
        final(m).base() == old(m).base(),
        ({
            let t = tbl(tabs@[0].schema@, cur);
            let h = up_kept(t, name@, vals(r@), on@.act, colsof(*cs), args@);
            &&& x matches Ok((d, _)) ==> 1 + held_by(d) == h
            &&& spent(
                old(m).work(),
                final(m).work(),
                up_step_cost(t, name@, vals(r@), on@.act, colsof(*cs), args@),
                if x is Ok { (h - 1) as nat } else { 0 },
                !(x matches Err(DbErr::Store(_))),
            )
        }),
        ({
            let sc = tabs@[0].schema@;
            let want = up_step(tbl(sc, cur), name@, vals(r@), on@.act, colsof(*cs), args@);
            match x {
                Ok((d, b)) => want matches Ok((rs, k)) && ready(*final(m), with_rows(db, name@, rs)) && did(sc, cur, rs, vals(r@), d) && b == (k
                    > 0) && gone_of(d) == step_gone(tbl(sc, cur), name@, vals(r@), on@.act, colsof(*cs), args@) && put_by(d) == step_put(
                    tbl(sc, cur),
                    name@,
                    vals(r@),
                    on@.act,
                    colsof(*cs),
                    args@,
                ) && wrote_of(d, vals(r@)) == step_wrote(tbl(sc, cur), name@, vals(r@), on@.act, colsof(*cs), args@),
                Err(DbErr::Sql(e)) => want == Err::<(Seq<SRow>, nat), SqlErr>(e) && ready(*final(m), with_rows(db, name@, cur)),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(taken);
    hide(insert_key);
    hide(bind_update);
    hide(run_update);
    hide(update_cost);
    hide(find_cost);
    hide(given);
    hide(matching);
    let sc = &tabs[0].schema;
    let ghost n = name@;
    let ghost dc = with_rows(db, n, cur);
    let ghost t = tbl(sc@, cur);
    proof {
        lemma_with_rows_again(db, n, cur, cur);
        lemma_db_insert(db, n, t);
        assert(tabs_ok(tabs@, dc));
    }
    if let Err(e) = check_new_exec(sc, r) {
        return Err(DbErr::Sql(e));
    }
    match insert_one(m, &tabs[0].head, sc, r, Ghost(n), Ghost(db), Ghost(cur)) {
        Ok(_) => return Ok((Done::Put, true)),
        Err(DbErr::Store(e)) => return Err(DbErr::Store(e)),
        Err(DbErr::Sql(_)) => {},
    }
    let cs = match cs {
        None => return Ok((Done::Nothing, false)),
        Some(cs) => cs,
    };
    match finds(m, tabs, agrees_exec(cs, r), Ghost(dc)) {
        Err(e) => return Err(e),
        Ok(false) => return Err(DbErr::Sql(SqlErr::Unique)),
        Ok(true) => {},
    }
    let (sets, wher) = match &on.act {
        OnAct::Nothing => return Ok((Done::Nothing, false)),
        OnAct::Update { sets, wher } => (sets, wher),
    };
    let o = Outer { up: args.outer, scope, row: r };
    let a = Args { params: args.params, subs: args.subs, outer: Some(&o) };
    assert(a@ == beside(args@, sc@, vals(r@))) by {
        reveal_with_fuel(outerv, 2);
    }
    let (w, out) = match bind_update_exec(sc, name, sets, wher, a, Ghost(t)) {
        Err(e) => return Err(DbErr::Sql(e)),
        Ok(x) => x,
    };
    let ghost p = both_conds(agrees(cs@, vals(r@)), rv(w));
    let ghost o = rvs(out@);
    let pred = RExpr::Bin(BinOp::And, Box::new(agrees_exec(cs, r)), Box::new(w));
    assert(rv(pred) == p);
    match swap_rows(m, tabs, pred, out, Ghost(n), Ghost(dc)) {
        Err(e) => Err(e),
        Ok(d) => {
            proof {
                if let Ok((rs, _)) = run_update(t, p, o) {
                    lemma_with_rows_again(db, n, cur, rs);
                }
            }
            let b = match &d {
                Done::Swap { new, .. } => new.len() > 0,
                _ => false,
            };
            Ok((d, b))
        },
    }
}

// ---- all rows ----

/// The places that a list of notes takes.
pub open spec fn places(log: Seq<Done>) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        places(log.drop_last()) + 1 + held_by(log.last())
    }
}

/// All rows that were replaced.
pub open spec fn gones(log: Seq<Done>) -> Seq<SRow>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        gones(log.drop_last()) + gone_of(log.last())
    }
}

pub open spec fn puts(log: Seq<Done>) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        puts(log.drop_last()) + put_by(log.last())
    }
}

/// All rows that the notes, of the first rows of `w`, put in.
pub open spec fn wrotes(log: Seq<Done>, w: Seq<SRow>) -> Seq<SRow>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        wrotes(log.drop_last(), w) + wrote_of(log.last(), w[log.len() - 1])
    }
}

/// `st` are the rows of the table before, between and after the notes `log`, of the first rows of `w`.
pub open spec fn chain(sc: SSchema, st: Seq<Seq<SRow>>, w: Seq<SRow>, log: Seq<Done>) -> bool {
    &&& st.len() == log.len() + 1
    &&& log.len() <= w.len()
    &&& forall|j: int| 0 <= j < st.len() ==> table_wf(tbl(sc, #[trigger] st[j]))
    &&& forall|j: int| 0 <= j < log.len() ==> did(sc, st[j], st[j + 1], w[j], #[trigger] log[j])
}

proof fn lemma_chain_push(sc: SSchema, st: Seq<Seq<SRow>>, w: Seq<SRow>, log: Seq<Done>, b: Seq<SRow>, d: Done)
    requires
        chain(sc, st, w, log),
        log.len() < w.len(),
        did(sc, st.last(), b, w[log.len() as int], d),
        table_wf(tbl(sc, b)),
    ensures
        chain(sc, st.push(b), w, log.push(d)),
        places(log.push(d)) == places(log) + 1 + held_by(d),
{
    let (s, l) = (st.push(b), log.push(d));
    assert(l.drop_last() =~= log);
    assert forall|j: int| 0 <= j < s.len() implies table_wf(tbl(sc, #[trigger] s[j])) by {
        if j < st.len() {
            assert(s[j] == st[j]);
        }
    }
    assert forall|j: int| 0 <= j < l.len() implies did(sc, s[j], s[j + 1], w[j], #[trigger] l[j]) by {
        if j < log.len() {
            assert(l[j] == log[j]);
            assert(s[j] == st[j] && s[j + 1] == st[j + 1]);
        } else {
            assert(s[j] == st.last());
        }
    }
}

proof fn lemma_chain_pop(sc: SSchema, st: Seq<Seq<SRow>>, w: Seq<SRow>, log: Seq<Done>)
    requires
        chain(sc, st, w, log),
        log.len() > 0,
    ensures
        chain(sc, st.drop_last(), w, log.drop_last()),
        did(sc, st.drop_last().last(), st.last(), w[log.len() - 1], log.last()),
        table_wf(tbl(sc, st.drop_last().last())),
        places(log) == places(log.drop_last()) + 1 + held_by(log.last()),
        st.drop_last()[0] == st[0],
{
    let (s, l) = (st.drop_last(), log.drop_last());
    assert(log.last() == log[log.len() - 1]);
    assert(s.last() == st[log.len() - 1]);
    assert forall|j: int| 0 <= j < s.len() implies table_wf(tbl(sc, #[trigger] s[j])) by {
        assert(s[j] == st[j]);
    }
    assert forall|j: int| 0 <= j < l.len() implies did(sc, s[j], s[j + 1], w[j], #[trigger] l[j]) by {
        assert(l[j] == log[j]);
        assert(s[j] == st[j] && s[j + 1] == st[j + 1]);
    }
}

fn drop_done(d: Done) -> (r: Tracked<Room>)
    ensures
        r@.n() == held_by(d),
{
    match d {
        Done::Swap { new, gone, .. } => {
            let Tracked(mut p) = new.free();
            let Tracked(q) = gone.free();
            proof {
                p.join(q);
            }
            Tracked(p)
        },
        _ => Tracked(Room::none()),
    }
}

/// Undoes what the first rows of `new` did, last first.
#[verifier::spinoff_prover]
fn undo_all<M: OrderedMap>(m: &mut Meter<M>, hd: &Vec<u8>, sc: &Schema, new: &Vec<Row>, notes: Pile<Done>, Ghost(st): Ghost<Seq<Seq<SRow>>>, Ghost(
    n,
): Ghost<Name>, Ghost(db): Ghost<SDb>) -> (r: Result<(), M::Error>)
    requires
        at_table(db, n, sc@, hd@),
        chain(sc@, st, rows(new@), notes@),
        wide(new@, sc@.cols.len()),
        ready(*old(m), with_rows(db, n, st.last())),
        old(m).work().held >= places(notes@),
    ensures
        final(m).base() == old(m).base(),
        final(m).work().cmps == old(m).work().cmps,
        old(m).work().reads <= final(m).work().reads <= old(m).work().reads + places(notes@) * sc@.idx.len(),
        old(m).work().writes <= final(m).work().writes <= old(m).work().writes + places(notes@) * (1 + sc@.idx.len()),
        r is Ok ==> final(m).work().held == old(m).work().held - places(notes@),
        r is Ok ==> old(m).work().peak <= final(m).work().peak <= most(old(m).work().peak, old(m).work().held),
        match r {
            Ok(_) => ready(*final(m), with_rows(db, n, st[0])),
            Err(_) => broken(*final(m)),
        },
{
    let ghost b0 = m.work();
    let ghost e = 1 + sc@.idx.len();
    let ghost g = sc@.idx.len();
    let ghost all = places(notes@);
    let ghost w = rows(new@);
    let ghost mut st = st;
    let ghost first = st[0];
    let mut log = notes;
    while log.len() > 0
        invariant
            at_table(db, n, sc@, hd@),
            chain(sc@, st, w, log@),
            w == rows(new@),
            wide(new@, sc@.cols.len()),
            ready(*m, with_rows(db, n, st.last())),
            st[0] == first,
            b0 == old(m).work(),
            all == places(notes@),
            e == 1 + sc@.idx.len(),
            g == sc@.idx.len(),
            m.base() == old(m).base(),
            m.work().cmps == b0.cmps,
            b0.reads <= m.work().reads,
            m.work().reads + places(log@) * g <= b0.reads + all * g,
            b0.writes <= m.work().writes,
            m.work().writes + places(log@) * e <= b0.writes + all * e,
            m.work().held + all == b0.held + places(log@),
            b0.held >= all,
            places(log@) <= all,
            b0.peak <= m.work().peak <= most(b0.peak, b0.held),
        decreases log@.len(),
    {
        let ghost was = log@;
        proof {
            lemma_chain_pop(sc@, st, w, was);
            assert(was.len() <= w.len()) by {
                reveal(chain);
            }
        }
        let i = log.len() - 1;
        let Tracked(mut p) = m.take(Ghost(0));
        let d = match log.pop(Tracked(&mut p)) {
            Some(d) => d,
            None => return Ok(()),
        };
        let ghost h = 1 + held_by(d);
        let ghost left = places(log@);
        proof {
            assert((left + h) * g == left * g + h * g) by (nonlinear_arith);
            assert((left + h) * e == left * e + h * e) by (nonlinear_arith);
            assert(left * g >= 0 && left * e >= 0) by (nonlinear_arith);
            assert(w[i as int] == vals(new@[i as int]@));
        }
        undo_one(m, hd, sc, &new[i], &d, Ghost(st.drop_last().last()), Ghost(st.last()), Ghost(n), Ghost(db))?;
        let Tracked(q) = drop_done(d);
        proof {
            p.join(q);
            st = st.drop_last();
        }
        m.give(Tracked(p));
    }
    proof {
        assert(places(log@) == 0) by {
            reveal(places);
        }
        assert(st.last() == st[0]) by {
            reveal(chain);
        }
    }
    Ok(())
}

/// Drops the notes.
fn forget<M: OrderedMap>(m: &mut Meter<M>, log: Pile<Done>)
    requires
        old(m).work().held >= places(log@),
    ensures
        same_map(*old(m), *final(m)),
        final(m).work() == (Work { held: (old(m).work().held - places(log@)) as nat, ..old(m).work() }),
{
    let mut log = log;
    let ghost all = places(log@);
    while log.len() > 0
        invariant
            same_map(*old(m), *m),
            places(log@) <= all <= old(m).work().held,
            m.work() == (Work { held: (old(m).work().held - all + places(log@)) as nat, ..old(m).work() }),
        decreases log@.len(),
    {
        let ghost was = log@;
        let Tracked(mut p): Tracked<Room> = Tracked(Room::none());
        let d = match log.pop(Tracked(&mut p)) {
            Some(d) => d,
            None => return,
        };
        assert(log@ == was.drop_last() && d == was.last());
        assert(places(was) == places(was.drop_last()) + 1 + held_by(was.last()));
        let Tracked(q) = drop_done(d);
        proof {
            p.join(q);
        }
        m.give(Tracked(p));
    }
}

pub proof fn lemma_run_update_wf(t: STable, pred: SRExpr, out: Seq<SRExpr>)
    requires
        table_wf(t),
        out.len() == t.schema.cols.len(),
    ensures
        run_update(t, pred, out) matches Ok((rs, _)) ==> table_wf(tbl(t.schema, rs)),
{
    let st = SStage { pred, out, cap: None };
    assert(t == tbl(t.schema, t.rows));
    lemma_steps_width(st, Ok(Seq::empty()), t.rows);
    lemma_split(t.schema, t.rows, pred);
    if let Ok(new) = collect(st, t.rows) {
        lemma_insert_all_wf(t.schema, kept(pred, t.rows), new);
    }
}

pub proof fn lemma_up_step_wf(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    requires
        table_wf(t),
        r.len() == t.schema.cols.len(),
    ensures
        up_step(t, name, r, act, cs, args) matches Ok((rs, _)) ==> table_wf(tbl(t.schema, rs)),
{
    assert(t == tbl(t.schema, t.rows));
    if check_new(t.schema, r) is Ok && !taken(t.schema, t.rows, r) {
        lemma_insert_ok(t, r);
    }
    if let (Some(cs), SOnAct::Update { sets, wher }) = (cs, act) {
        if let Ok((w, out)) = bind_update(t, name, sets, wher, beside(args, t.schema, r)) {
            assert(out.len() == t.schema.cols.len());
            lemma_run_update_wf(t, both_conds(agrees(cs, r), w), out);
        }
    }
}

proof fn lemma_up_all_wf(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    requires
        table_wf(t),
        forall|i: int| 0 <= i < new.len() ==> (#[trigger] new[i]).len() == t.schema.cols.len(),
    ensures
        up_all(t, name, new, act, cs, args) matches Ok((rs, _)) ==> table_wf(tbl(t.schema, rs)),
    decreases new.len(),
{
    reveal(up_all);
    assert(t == tbl(t.schema, t.rows));
    if new.len() > 0 {
        lemma_up_step_wf(t, name, new[0], act, cs, args);
        if let Ok((rs, _)) = up_step(t, name, new[0], act, cs, args) {
            assert forall|i: int| 0 <= i < new.skip(1).len() implies (#[trigger] new.skip(1)[i]).len() == t.schema.cols.len() by {
                assert(new.skip(1)[i] == new[i + 1]);
            }
            lemma_up_all_wf(tbl(t.schema, rs), name, new.skip(1), act, cs, args);
        }
    }
}

pub proof fn lemma_proposed_width(src: SStmt, args: SArgs, db: SDb)
    ensures
        proposed(src, args, db) matches Ok(new) ==> forall|i: int|
            0 <= i < new.len() ==> (#[trigger] new[i]).len() == db[into_table(src)].schema.cols.len(),
{
    reveal(proposed);
    match src {
        SStmt::Insert { table, cols, rows } => lemma_plan_width(db[table], table, cols, rows, args),
        SStmt::InsertSelect { table, cols, q } => lemma_plan_select_width(db[table].schema, table, cols, q, args, db),
        _ => {},
    }
}

pub proof fn lemma_upsert_wf(src: SStmt, on: SOn, args: SArgs, db: SDb)
    requires
        db_wf(db),
    ensures
        sem_one(SStmt::Upsert { src: Box::new(src), on }, args, db) matches Ok((d, _)) ==> db_wf(d),
{
    reveal(upsert_sem);
    let n = into_table(src);
    lemma_sem_upsert(src, on, args, db);
    lemma_wf_at(db);
    if db.dom().contains(n) {
        let t = db[n];
        if let Ok(cs) = bind_on(t, n, on, args) {
            if let Ok(new) = proposed(src, args, db) {
                lemma_proposed_width(src, args, db);
                lemma_up_all_wf(t, n, new, on.act, cs, args);
                if let Ok((rs, _)) = up_all(t, n, new, on.act, cs, args) {
                    lemma_db_insert(db, n, tbl(t.schema, rs));
                }
            }
        }
    }
}

/// `sem::up_all` and `cost::up_cost`, for the rows from the `i`-th on.
proof fn lemma_up_next(t: STable, name: Name, w: Seq<SRow>, i: int, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    requires
        0 <= i < w.len(),
    ensures
        ({
            let c = up_step_cost(t, name, w[i], act, cs, args);
            let x = up_all(t, name, w.skip(i), act, cs, args);
            let y = up_cost(t, name, w.skip(i), act, cs, args);
            &&& y.reads >= c.reads && y.writes >= c.writes && y.cmps >= c.cmps && y.peak >= c.peak
            &&& match up_step(t, name, w[i], act, cs, args) {
                Err(e) => x == Err::<(Seq<SRow>, nat), SqlErr>(e) && y == c,
                Ok((rs, k)) => {
                    let u = tbl(t.schema, rs);
                    let h = up_kept(t, name, w[i], act, cs, args);
                    let d = up_cost(u, name, w.skip(i + 1), act, cs, args);
                    &&& x == match up_all(u, name, w.skip(i + 1), act, cs, args) {
                        Err(e) => Err(e),
                        Ok((rs, n)) => Ok((rs, n + if k > 0 { 1nat } else { 0nat })),
                    }
                    &&& y.reads == c.reads + h * t.schema.idx.len() + d.reads
                    &&& y.writes == c.writes + h * (1 + t.schema.idx.len()) + d.writes
                    &&& y.cmps == c.cmps + d.cmps
                    &&& y.peak == h + most(c.peak, d.peak)
                },
            }
        }),
{
    hide(up_step);
    reveal(up_all);
    reveal(up_cost);
    assert(w.skip(i)[0] == w[i]);
    assert(w.skip(i).skip(1) =~= w.skip(i + 1));
    let h = up_kept(t, name, w[i], act, cs, args);
    lemma_mul_step(h, t.schema.idx.len());
    lemma_mul_step(h, 1 + t.schema.idx.len());
}

/// `cost::up_gone` and `cost::up_put`, likewise.
proof fn lemma_moves_next(t: STable, name: Name, w: Seq<SRow>, i: int, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs, log: Seq<Done>, d: Done)
    requires
        0 <= i < w.len(),
        up_step(t, name, w[i], act, cs, args) is Ok,
        gone_of(d) == step_gone(t, name, w[i], act, cs, args),
        put_by(d) == step_put(t, name, w[i], act, cs, args),
    ensures
        ({
            let u = tbl(t.schema, (up_step(t, name, w[i], act, cs, args)->Ok_0).0);
            &&& gones(log) + up_gone(t, name, w.skip(i), act, cs, args) == gones(log.push(d)) + up_gone(u, name, w.skip(i + 1), act, cs, args)
            &&& puts(log) + up_put(t, name, w.skip(i), act, cs, args) == puts(log.push(d)) + up_put(u, name, w.skip(i + 1), act, cs, args)
        }),
{
    hide(up_step);
    hide(step_gone);
    hide(step_put);
    hide(check_new);
    hide(taken);
    hide(bind_update);
    reveal(up_gone);
    reveal(up_put);
    assert(w.skip(i)[0] == w[i]);
    assert(w.skip(i).skip(1) =~= w.skip(i + 1));
    assert(log.push(d).drop_last() =~= log);
    let u = tbl(t.schema, (up_step(t, name, w[i], act, cs, args)->Ok_0).0);
    assert(gones(log) + up_gone(t, name, w.skip(i), act, cs, args) =~= gones(log.push(d)) + up_gone(u, name, w.skip(i + 1), act, cs, args));
}

/// `sem::up_wrote`, likewise.
proof fn lemma_wrote_next(t: STable, name: Name, w: Seq<SRow>, i: int, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs, log: Seq<Done>, d: Done)
    requires
        0 <= i < w.len(),
        log.len() == i,
        up_step(t, name, w[i], act, cs, args) is Ok,
        wrote_of(d, w[i]) == step_wrote(t, name, w[i], act, cs, args),
    ensures
        ({
            let u = tbl(t.schema, (up_step(t, name, w[i], act, cs, args)->Ok_0).0);
            wrotes(log, w) + up_wrote(t, name, w.skip(i), act, cs, args) == wrotes(log.push(d), w) + up_wrote(u, name, w.skip(i + 1), act, cs, args)
        }),
{
    hide(up_step);
    hide(step_wrote);
    hide(wrote_of);
    reveal(up_wrote);
    assert(w.skip(i)[0] == w[i]);
    assert(w.skip(i).skip(1) =~= w.skip(i + 1));
    assert(log.push(d).drop_last() =~= log);
    let u = tbl(t.schema, (up_step(t, name, w[i], act, cs, args)->Ok_0).0);
    assert(wrotes(log, w) + up_wrote(t, name, w.skip(i), act, cs, args) =~= wrotes(log.push(d), w) + up_wrote(u, name, w.skip(i + 1), act, cs, args));
}

/// From `b0` to `b` no more was spent than `total` without `rest`, and without what it takes to undo the `h` places of notes.
spec fn on_bill(b0: Work, b: Work, total: Cost, rest: Cost, h: nat, g: nat) -> bool {
    &&& b0.reads <= b.reads && b.reads + h * g + rest.reads <= b0.reads + total.reads
    &&& b0.writes <= b.writes && b.writes + h * (1 + g) + rest.writes <= b0.writes + total.writes
    &&& b0.cmps <= b.cmps && b.cmps + rest.cmps <= b0.cmps + total.cmps
    &&& b.held == b0.held + h
    &&& h + rest.peak <= total.peak
    &&& b0.peak <= b.peak <= most(b0.peak, b0.held + total.peak)
}

proof fn lemma_bill_start(b0: Work, total: Cost, g: nat)
    ensures
        on_bill(b0, b0, total, total, 0, g),
{
    assert(0 * g == 0 && 0 * (1 + g) == 0) by (nonlinear_arith);
}

/// A row cost `c`; `d` is for those after it.
proof fn lemma_bill_next(b0: Work, b1: Work, b2: Work, b3: Work, total: Cost, y: Cost, c: Cost, d: Cost, h0: nat, h: nat, g: nat)
    requires
        on_bill(b0, b1, total, y, h0, g),
        h >= 1,
        spent(b1, b2, c, (h - 1) as nat, true),
        b3 == (Work { held: b2.held + 1, peak: most(b2.peak, b2.held + 1), ..b2 }),
        y.reads == c.reads + h * g + d.reads,
        y.writes == c.writes + h * (1 + g) + d.writes,
        y.cmps == c.cmps + d.cmps,
        y.peak == h + most(c.peak, d.peak),
    ensures
        on_bill(b0, b3, total, d, h0 + h, g),
{
    let e = 1 + g;
    assert((h0 + h) * g == h0 * g + h * g) by (nonlinear_arith);
    assert((h0 + h) * e == h0 * e + h * e) by (nonlinear_arith);
}

/// The last thing cost `c`, no more than the rest.
proof fn lemma_bill_ends(b0: Work, b1: Work, b2: Work, total: Cost, y: Cost, c: Cost, h0: nat, g: nat, ok: bool)
    requires
        on_bill(b0, b1, total, y, h0, g),
        spent(b1, b2, c, 0, ok),
        y.reads >= c.reads,
        y.writes >= c.writes,
        y.cmps >= c.cmps,
        y.peak >= c.peak,
    ensures
        ok ==> on_bill(b0, b2, total, free_of_charge(), h0, g),
        !ok ==> spent(b0, b2, total, 0, false),
{
    lemma_mul_step(h0, g);
    lemma_mul_step(h0, 1 + g);
}

proof fn lemma_ready_same<M: OrderedMap>(a: Meter<M>, b: Meter<M>, db: SDb)
    requires
        same_map(a, b),
        ready(a, db),
    ensures
        ready(b, db),
{
}

fn note<M: OrderedMap>(m: &mut Meter<M>, log: &mut Pile<Done>, d: Done)
    ensures
        final(log)@ == old(log)@.push(d),
        same_map(*old(m), *final(m)),
        ({
            let b = old(m).work();
            final(m).work() == (Work { held: b.held + 1, peak: most(b.peak, b.held + 1), ..b })
        }),
{
    let Tracked(mut p) = m.take(Ghost(1));
    log.push(d, Tracked(&mut p));
}

/// After the first `i` rows of `w`, `count` of which wrote.
spec fn so_far(
    sc: SSchema,
    base: Seq<SRow>,
    n: Name,
    w: Seq<SRow>,
    act: SOnAct,
    cs: Option<Seq<usize>>,
    args: SArgs,
    b0: Work,
    b: Work,
    log: Seq<Done>,
    st: Seq<Seq<SRow>>,
    i: int,
    count: nat,
) -> bool {
    &&& 0 <= i <= w.len()
    &&& log.len() == i
    &&& chain(sc, st, w, log)
    &&& st.len() == i + 1
    &&& st[0] == base
    &&& table_wf(tbl(sc, st.last()))
    &&& up_all(tbl(sc, base), n, w, act, cs, args) == match up_all(tbl(sc, st.last()), n, w.skip(i), act, cs, args) {
        Err(e) => Err::<(Seq<SRow>, nat), SqlErr>(e),
        Ok((rs, k)) => Ok((rs, k + count)),
    }
    &&& up_gone(tbl(sc, base), n, w, act, cs, args) == gones(log) + up_gone(tbl(sc, st.last()), n, w.skip(i), act, cs, args)
    &&& up_put(tbl(sc, base), n, w, act, cs, args) == puts(log) + up_put(tbl(sc, st.last()), n, w.skip(i), act, cs, args)
    &&& up_wrote(tbl(sc, base), n, w, act, cs, args) == wrotes(log, w) + up_wrote(tbl(sc, st.last()), n, w.skip(i), act, cs, args)
    &&& on_bill(
        b0,
        b,
        up_cost(tbl(sc, base), n, w, act, cs, args),
        up_cost(tbl(sc, st.last()), n, w.skip(i), act, cs, args),
        places(log),
        sc.idx.len(),
    )
}

/// One more row is done, which `up_one` did (`b1` to `b2`) and `note` noted (`b3`).
#[verifier::spinoff_prover]
proof fn lemma_round_done(
    sc: SSchema,
    base: Seq<SRow>,
    n: Name,
    w: Seq<SRow>,
    act: SOnAct,
    cs: Option<Seq<usize>>,
    args: SArgs,
    b0: Work,
    b1: Work,
    b2: Work,
    b3: Work,
    log: Seq<Done>,
    st: Seq<Seq<SRow>>,
    i: int,
    count: nat,
    d: Done,
    rs: Seq<SRow>,
    k: nat,
)
    requires
        so_far(sc, base, n, w, act, cs, args, b0, b1, log, st, i, count),
        i < w.len(),
        w[i].len() == sc.cols.len(),
        up_step(tbl(sc, st.last()), n, w[i], act, cs, args) == Ok::<(Seq<SRow>, nat), SqlErr>((rs, k)),
        did(sc, st.last(), rs, w[i], d),
        gone_of(d) == step_gone(tbl(sc, st.last()), n, w[i], act, cs, args),
        put_by(d) == step_put(tbl(sc, st.last()), n, w[i], act, cs, args),
        wrote_of(d, w[i]) == step_wrote(tbl(sc, st.last()), n, w[i], act, cs, args),
        1 + held_by(d) == up_kept(tbl(sc, st.last()), n, w[i], act, cs, args),
        spent(b1, b2, up_step_cost(tbl(sc, st.last()), n, w[i], act, cs, args), held_by(d), true),
        b3 == (Work { held: b2.held + 1, peak: most(b2.peak, b2.held + 1), ..b2 }),
    ensures
        so_far(sc, base, n, w, act, cs, args, b0, b3, log.push(d), st.push(rs), i + 1, count + if k > 0 { 1nat } else { 0nat }),
{
    hide(did);
    hide(chain);
    hide(places);
    hide(up_step);
    hide(up_step_cost);
    hide(up_kept);
    hide(table_wf);
    hide(step_gone);
    hide(step_put);
    hide(step_wrote);
    hide(held_by);
    hide(gone_of);
    hide(put_by);
    hide(wrote_of);
    hide(on_bill);
    let g = sc.idx.len();
    let cur = st.last();
    let total = up_cost(tbl(sc, base), n, w, act, cs, args);
    let y = up_cost(tbl(sc, cur), n, w.skip(i), act, cs, args);
    let c = up_step_cost(tbl(sc, cur), n, w[i], act, cs, args);
    let s = st.push(rs);
    lemma_up_next(tbl(sc, cur), n, w, i, act, cs, args);
    lemma_up_step_wf(tbl(sc, cur), n, w[i], act, cs, args);
    lemma_chain_push(sc, st, w, log, rs, d);
    assert(s.last() == rs);
    assert(s[0] == st[0]);
    lemma_moves_next(tbl(sc, cur), n, w, i, act, cs, args, log, d);
    lemma_wrote_next(tbl(sc, cur), n, w, i, act, cs, args, log, d);
    let z = up_cost(tbl(sc, rs), n, w.skip(i + 1), act, cs, args);
    lemma_bill_next(b0, b1, b2, b3, total, y, c, z, places(log), 1 + held_by(d), g);
}

/// The next row. True: it wrote.
#[verifier::spinoff_prover]
fn up_round<M: OrderedMap>(
    m: &mut Meter<M>,
    tabs: &Vec<Tab>,
    name: &Vec<u8>,
    scope: &Vec<ScopeCol>,
    new: &Vec<Row>,
    i: usize,
    log: &mut Pile<Done>,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(st): Ghost<Seq<Seq<SRow>>>,
    Ghost(b0): Ghost<Work>,
    Ghost(count): Ghost<nat>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(bool, Ghost<Seq<Seq<SRow>>>), DbErr<M::Error>>)
    requires
        tabs@.len() == 1,
        tabs@[0].name@ == name@,
        at_table(db, name@, tabs@[0].schema@, tabs@[0].head@),
        name@.len() <= MAX_NAME,
        wide(new@, tabs@[0].schema@.cols.len()),
        scopev(scope@) == scope_of(excluded_name(), tabs@[0].schema@.cols),
        i < new@.len(),
        ready(*old(m), with_rows(db, name@, st.last())),
        so_far(
            tabs@[0].schema@,
            db[name@].rows,
            name@,
            rows(new@),
            on@.act,
            colsof(*cs),
            args@,
            b0,
            old(m).work(),
            old(log)@,
            st,
            i as int,
            count,
        ),
    ensures
        final(m).base() == old(m).base(),
        ({
            let sc = tabs@[0].schema@;
            let w = rows(new@);
            let t = tbl(sc, db[name@].rows);
            let want = up_all(t, name@, w, on@.act, colsof(*cs), args@);
            let c = up_cost(t, name@, w, on@.act, colsof(*cs), args@);
            match r {
                Err(DbErr::Store(_)) => broken(*final(m)) && spent(b0, final(m).work(), c, 0, false),
                Err(DbErr::Sql(e)) => {
                    &&& final(log)@ == old(log)@
                    &&& ready(*final(m), with_rows(db, name@, st.last()))
                    &&& on_bill(b0, final(m).work(), c, free_of_charge(), places(old(log)@), sc.idx.len())
                    &&& want == Err::<(Seq<SRow>, nat), SqlErr>(e)
                },
                Ok((b, s)) => {
                    let k = count + if b { 1nat } else { 0nat };
                    &&& ready(*final(m), with_rows(db, name@, s@.last()))
                    &&& so_far(
                        sc,
                        db[name@].rows,
                        name@,
                        w,
                        on@.act,
                        colsof(*cs),
                        args@,
                        b0,
                        final(m).work(),
                        final(log)@,
                        s@,
                        i + 1,
                        k,
                    )
                },
            }
        }),
{
    hide(at_table);
    hide(did);
    hide(chain);
    hide(places);
    hide(up_step);
    hide(up_step_cost);
    hide(up_kept);
    let ghost sc = tabs@[0].schema;
    let ghost n = name@;
    let ghost w = rows(new@);
    let ghost act = on@.act;
    let ghost cv = colsof(*cs);
    let ghost av = args@;
    let ghost g = sc@.idx.len();
    let ghost total = up_cost(tbl(sc@, db[n].rows), n, w, act, cv, av);
    let ghost cur = st.last();
    let ghost h0 = places(log@);
    let ghost b1 = m.work();
    let ghost y = up_cost(tbl(sc@, cur), n, w.skip(i as int), act, cv, av);
    let ghost c = up_step_cost(tbl(sc@, cur), n, w[i as int], act, cv, av);
    proof {
        lemma_up_next(tbl(sc@, cur), n, w, i as int, act, cv, av);
        lemma_up_step_wf(tbl(sc@, cur), n, w[i as int], act, cv, av);
        assert(w[i as int] == vals(new@[i as int]@));
    }
    match up_one(m, tabs, name, scope, &new[i], on, cs, args, Ghost(cur), Ghost(db)) {
        Err(e) => {
            proof {
                lemma_bill_ends(b0, b1, m.work(), total, y, c, h0, g, e is Sql);
            }
            Err(e)
        },
        Ok((d, b)) => {
            let ghost was = log@;
            let ghost (rs, k) = up_step(tbl(sc@, cur), n, w[i as int], act, cv, av)->Ok_0;
            let ghost m1 = *m;
            note(m, log, d);
            let ghost s = st.push(rs);
            proof {
                assert(s.last() == rs);
                lemma_ready_same(m1, *m, with_rows(db, n, rs));
                assert(w[i as int].len() == sc@.cols.len());
                lemma_round_done(sc@, db[n].rows, n, w, act, cv, av, b0, b1, m1.work(), m.work(), was, st, i as int, count, d, rs, k);
            }
            Ok((b, Ghost(s)))
        },
    }
}

/// The rounds of `up_loop`.
#[verifier::spinoff_prover]
fn up_rounds<M: OrderedMap>(
    m: &mut Meter<M>,
    tabs: &Vec<Tab>,
    name: &Vec<u8>,
    scope: &Vec<ScopeCol>,
    new: &Vec<Row>,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: (Pile<Done>, Ghost<Seq<Seq<SRow>>>, Result<usize, DbErr<M::Error>>))
    requires
        ready(*old(m), with_rows(db, name@, db[name@].rows)),
        so_far(
            tabs@[0].schema@,
            db[name@].rows,
            name@,
            rows(new@),
            on@.act,
            colsof(*cs),
            args@,
            old(m).work(),
            old(m).work(),
            Seq::empty(),
            seq![db[name@].rows],
            0,
            0,
        ),
        scopev(scope@) == scope_of(excluded_name(), tabs@[0].schema@.cols),
        tabs@.len() == 1,
        tabs@[0].name@ == name@,
        at_table(db, name@, tabs@[0].schema@, tabs@[0].head@),
        name@.len() <= MAX_NAME,
        wide(new@, tabs@[0].schema@.cols.len()),
    ensures
        final(m).base() == old(m).base(),
        ({
            let sc = tabs@[0].schema@;
            let w = rows(new@);
            let t = tbl(sc, db[name@].rows);
            let want = up_all(t, name@, w, on@.act, colsof(*cs), args@);
            let c = up_cost(t, name@, w, on@.act, colsof(*cs), args@);
            let (log, st, x) = (r.0@, r.1@, r.2);
            match x {
                Err(DbErr::Store(_)) => broken(*final(m)) && spent(old(m).work(), final(m).work(), c, 0, false),
                _ => {
                    &&& chain(sc, st, w, log)
                    &&& st[0] == db[name@].rows
                    &&& ready(*final(m), with_rows(db, name@, st.last()))
                    &&& on_bill(old(m).work(), final(m).work(), c, free_of_charge(), places(log), sc.idx.len())
                    &&& x matches Ok(k) ==> want == Ok::<(Seq<SRow>, nat), SqlErr>((st.last(), k as nat)) && gones(log) == up_gone(
                        t,
                        name@,
                        w,
                        on@.act,
                        colsof(*cs),
                        args@,
                    ) && puts(log) == up_put(t, name@, w, on@.act, colsof(*cs), args@) && wrotes(log, w) == up_wrote(
                        t,
                        name@,
                        w,
                        on@.act,
                        colsof(*cs),
                        args@,
                    )
                    &&& x matches Err(DbErr::Sql(e)) ==> want == Err::<(Seq<SRow>, nat), SqlErr>(e)
                },
            }
        }),
{
    let sc = &tabs[0].schema;
    let ghost n = name@;
    let ghost w = rows(new@);
    let ghost act = on@.act;
    let ghost cv = colsof(*cs);
    let ghost av = args@;
    let ghost b0 = m.work();
    let ghost base = db[n].rows;
    let mut log: Pile<Done> = Pile::new();
    let ghost mut st: Seq<Seq<SRow>> = seq![base];
    let mut count: usize = 0;
    let mut i: usize = 0;
    assert(log@ =~= Seq::empty());
    while i < new.len()
        invariant
            tabs@.len() == 1,
            sc == tabs@[0].schema,
            tabs@[0].name@ == n,
            n == name@,
            at_table(db, n, sc@, tabs@[0].head@),
            n.len() <= MAX_NAME,
            wide(new@, sc@.cols.len()),
            scopev(scope@) == scope_of(excluded_name(), sc@.cols),
            w == rows(new@),
            act == on@.act,
            cv == colsof(*cs),
            av == args@,
            i <= new@.len(),
            count <= i,
            ready(*m, with_rows(db, n, st.last())),
            b0 == old(m).work(),
            base == db[n].rows,
            m.base() == old(m).base(),
            so_far(sc@, base, n, w, act, cv, av, b0, m.work(), log@, st, i as int, count as nat),
        decreases new@.len() - i,
    {
        let ghost b1 = m.work();
        let ghost l1 = log@;
        match up_round(m, tabs, name, scope, new, i, &mut log, on, cs, args, Ghost(st), Ghost(b0), Ghost(count as nat), Ghost(db)) {
            Err(e) => {
                proof {
                    lemma_far_ends(sc@, base, n, w, act, cv, av, b0, b1, l1, st, i as int, count as nat);
                }
                return (log, Ghost(st), Err(e));
            },
            Ok((b, _s)) => {
                if b {
                    count += 1;
                }
                proof {
                    st = _s@;
                }
            },
        }
        i += 1;
    }
    proof {
        lemma_far_ends(sc@, base, n, w, act, cv, av, b0, m.work(), log@, st, i as int, count as nat);
    }
    (log, Ghost(st), Ok(count))
}

/// `sem::up_all`, with the notes of what the rows did and the table before and after each.
#[verifier::spinoff_prover]
fn up_loop<M: OrderedMap>(
    m: &mut Meter<M>,
    tabs: &Vec<Tab>,
    name: &Vec<u8>,
    new: &Vec<Row>,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: (Pile<Done>, Ghost<Seq<Seq<SRow>>>, Result<usize, DbErr<M::Error>>))
    requires
        ready(*old(m), with_rows(db, name@, db[name@].rows)),
        tabs@.len() == 1,
        tabs@[0].name@ == name@,
        at_table(db, name@, tabs@[0].schema@, tabs@[0].head@),
        table_wf(tbl(tabs@[0].schema@, db[name@].rows)),
        name@.len() <= MAX_NAME,
        wide(new@, tabs@[0].schema@.cols.len()),
    ensures
        final(m).base() == old(m).base(),
        ({
            let sc = tabs@[0].schema@;
            let w = rows(new@);
            let t = tbl(sc, db[name@].rows);
            let want = up_all(t, name@, w, on@.act, colsof(*cs), args@);
            let c = up_cost(t, name@, w, on@.act, colsof(*cs), args@);
            let (log, st, x) = (r.0@, r.1@, r.2);
            match x {
                Err(DbErr::Store(_)) => broken(*final(m)) && spent(old(m).work(), final(m).work(), c, 0, false),
                _ => {
                    &&& chain(sc, st, w, log)
                    &&& st[0] == db[name@].rows
                    &&& ready(*final(m), with_rows(db, name@, st.last()))
                    &&& on_bill(old(m).work(), final(m).work(), c, free_of_charge(), places(log), sc.idx.len())
                    &&& x matches Ok(k) ==> want == Ok::<(Seq<SRow>, nat), SqlErr>((st.last(), k as nat)) && gones(log) == up_gone(
                        t,
                        name@,
                        w,
                        on@.act,
                        colsof(*cs),
                        args@,
                    ) && puts(log) == up_put(t, name@, w, on@.act, colsof(*cs), args@) && wrotes(log, w) == up_wrote(
                        t,
                        name@,
                        w,
                        on@.act,
                        colsof(*cs),
                        args@,
                    )
                    &&& x matches Err(DbErr::Sql(e)) ==> want == Err::<(Seq<SRow>, nat), SqlErr>(e)
                },
            }
        }),
{
    let sc = &tabs[0].schema;
    let ghost n = name@;
    let ghost w = rows(new@);
    let scope = excluded_scope(sc);
    proof {
        lemma_far_start(sc@, db[n].rows, n, w, on@.act, colsof(*cs), args@, m.work(), Seq::empty());
    }
    up_rounds(m, tabs, name, &scope, new, on, cs, args, Ghost(db))
}

proof fn lemma_far_start(sc: SSchema, base: Seq<SRow>, n: Name, w: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs, b0: Work, log: Seq<Done>)
    requires
        log.len() == 0,
        table_wf(tbl(sc, base)),
    ensures
        so_far(sc, base, n, w, act, cs, args, b0, b0, log, seq![base], 0, 0),
{
    assert(w.skip(0) =~= w);
    assert(wrotes(log, w) + up_wrote(tbl(sc, base), n, w, act, cs, args) =~= up_wrote(tbl(sc, base), n, w, act, cs, args));
    assert(gones(log) + up_gone(tbl(sc, base), n, w, act, cs, args) =~= up_gone(tbl(sc, base), n, w, act, cs, args));
    lemma_bill_start(b0, up_cost(tbl(sc, base), n, w, act, cs, args), sc.idx.len());
}

/// What `so_far` says when no row is left, or the next is wrong.
proof fn lemma_far_ends(
    sc: SSchema,
    base: Seq<SRow>,
    n: Name,
    w: Seq<SRow>,
    act: SOnAct,
    cs: Option<Seq<usize>>,
    args: SArgs,
    b0: Work,
    b: Work,
    log: Seq<Done>,
    st: Seq<Seq<SRow>>,
    i: int,
    count: nat,
)
    requires
        so_far(sc, base, n, w, act, cs, args, b0, b, log, st, i, count),
    ensures
        chain(sc, st, w, log),
        st[0] == base,
        i == w.len() ==> {
            &&& up_all(tbl(sc, base), n, w, act, cs, args) == Ok::<(Seq<SRow>, nat), SqlErr>((st.last(), count))
            &&& up_gone(tbl(sc, base), n, w, act, cs, args) == gones(log)
            &&& up_put(tbl(sc, base), n, w, act, cs, args) == puts(log)
            &&& up_wrote(tbl(sc, base), n, w, act, cs, args) == wrotes(log, w)
            &&& on_bill(b0, b, up_cost(tbl(sc, base), n, w, act, cs, args), free_of_charge(), places(log), sc.idx.len())
        },
{
    lemma_up_none(tbl(sc, st.last()), n, w.skip(i), act, cs, args);
    lemma_no_more(gones(log));
    lemma_no_more(wrotes(log, w));
}

proof fn lemma_no_more(a: Seq<SRow>)
    ensures
        a + Seq::<SRow>::empty() == a,
{
    assert(a + Seq::<SRow>::empty() =~= a);
}

proof fn lemma_up_none(t: STable, name: Name, w: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs)
    ensures
        w.len() == 0 ==> {
            &&& up_all(t, name, w, act, cs, args) == Ok::<(Seq<SRow>, nat), SqlErr>((t.rows, 0))
            &&& up_cost(t, name, w, act, cs, args) == free_of_charge()
            &&& up_gone(t, name, w, act, cs, args) == Seq::<SRow>::empty()
            &&& up_put(t, name, w, act, cs, args) == 0
            &&& up_wrote(t, name, w, act, cs, args) == Seq::<SRow>::empty()
        },
{
    hide(up_step);
    reveal(up_all);
    reveal(up_cost);
    reveal(up_gone);
    reveal(up_put);
    reveal(up_wrote);
}

/// `sem::up_all`, and the check at the end.
pub open spec fn up_checked(db: SDb, n: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Res<(Seq<SRow>, nat)> {
    match up_all(db[n], n, new, act, cs, args) {
        Err(e) => Err(e),
        Ok((rs, k)) => if refs_ok(with_rows(db, n, rs)) {
            Ok((rs, k))
        } else {
            Err(SqlErr::ForeignKey)
        },
    }
}

/// What RETURNING, if there is one, gives for the rows `w`.
pub open spec fn back_rows(st: Option<SStage>, w: Seq<SRow>) -> Res<Seq<SRow>> {
    match st {
        None => Ok(Seq::empty()),
        Some(q) => collect(q, w),
    }
}

pub open spec fn stagev(st: Option<&Stage>) -> Option<SStage> {
    match st {
        None => None,
        Some(q) => Some(q@),
    }
}

/// `up_checked`, and what is given back.
pub open spec fn up_answer(db: SDb, n: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs, st: Option<SStage>) -> Res<
    (Seq<SRow>, nat, Seq<SRow>),
> {
    match up_all(db[n], n, new, act, cs, args) {
        Err(e) => Err(e),
        Ok((rs, k)) => match back_rows(st, up_wrote(db[n], n, new, act, cs, args)) {
            Err(e) => Err(e),
            Ok(out) => if refs_ok(with_rows(db, n, rs)) {
                Ok((rs, k, out))
            } else {
                Err(SqlErr::ForeignKey)
            },
        },
    }
}

/// The most rows that are given back.
pub open spec fn back_most(db: SDb, n: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs, st: Option<SStage>) -> nat {
    if st is Some && up_all(db[n], n, new, act, cs, args) is Ok {
        up_wrote(db[n], n, new, act, cs, args).len()
    } else {
        0
    }
}

pub open spec fn and_back(c: Cost, k: nat) -> Cost {
    Cost { peak: k + c.peak, ..c }
}

/// More rows for a stage.
fn stage_more<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, s: &mut Sink, v: &Vec<Row>)
    requires
        wide(old(s).rows@, q.out@.len()),
    ensures
        same_map(*old(m), *final(m)),
        grown(old(m).work(), final(m).work(), final(s).rows@.len() - old(s).rows@.len()),
        final(s).acc() == steps(q@, old(s).acc(), rows(v@)),
        old(s).rows@.len() <= final(s).rows@.len() <= old(s).rows@.len() + v@.len(),
        wide(final(s).rows@, q.out@.len()),
{
    let ghost w = rows(v@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < v.len()
        invariant
            i <= v@.len(),
            w == rows(v@),
            same_map(*old(m), *m),
            grown(old(m).work(), m.work(), s.rows@.len() - old(s).rows@.len()),
            steps(q@, s.acc(), w.skip(i as int)) == steps(q@, old(s).acc(), w),
            old(s).rows@.len() <= s.rows@.len() <= old(s).rows@.len() + i,
            wide(s.rows@, q.out@.len()),
        decreases v@.len() - i,
    {
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(w.skip(i as int)[0] == vals(v@[i as int]@));
        step_exec(m, q, s, &v[i]);
        i += 1;
    }
}

/// `collect` of the rows that the notes put in.
#[verifier::spinoff_prover]
fn collect_log<M: OrderedMap>(m: &mut Meter<M>, q: &Stage, new: &Vec<Row>, log: &Pile<Done>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        log@.len() <= new@.len(),
    ensures
        same_map(*old(m), *final(m)),
        ({
            let (w0, w1) = (old(m).work(), final(m).work());
            &&& w1 == (Work { held: w1.held, peak: w1.peak, ..w0 })
            &&& w1.held == w0.held + if r is Ok { r->Ok_0@.len() } else { 0 }
            &&& w0.peak <= w1.peak <= most(w0.peak, w0.held + wrotes(log@, rows(new@)).len())
        }),
        match r {
            Ok(v) => collect(q@, wrotes(log@, rows(new@))) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && v@.len() <= wrotes(log@, rows(new@)).len(),
            Err(e) => collect(q@, wrotes(log@, rows(new@))) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    let mut s = Sink::new();
    let ghost w = rows(new@);
    let ghost l = log@;
    let ghost start = s.acc();
    let mut i = 0;
    assert(l.take(0) =~= Seq::empty());
    while i < log.len()
        invariant
            i <= l.len() <= new@.len(),
            l == log@,
            w == rows(new@),
            start == Ok::<Seq<SRow>, SqlErr>(Seq::empty()),
            same_map(*old(m), *m),
            grown(old(m).work(), m.work(), s.rows@.len() as int),
            s.acc() == steps(q@, start, wrotes(l.take(i as int), w)),
            s.rows@.len() <= wrotes(l.take(i as int), w).len(),
            wide(s.rows@, q.out@.len()),
        decreases l.len() - i,
    {
        let ghost a = wrotes(l.take(i as int), w);
        let ghost b = wrote_of(l[i as int], w[i as int]);
        let ghost s0 = s;
        proof {
            assert(l.take(i + 1).drop_last() =~= l.take(i as int));
            assert(l.take(i + 1).last() == l[i as int]);
            assert(wrotes(l.take(i + 1), w) == a + b);
            lemma_steps_add(q@, start, a, b);
        }
        match log.at(i) {
            Done::Nothing => {
                assert(a + b =~= a);
            },
            Done::Put => {
                assert(b.skip(1) =~= Seq::empty());
                assert(b[0] == vals(new@[i as int]@));
                step_exec(m, q, &mut s, &new[i]);
                assert(steps(q@, s0.acc(), b) == steps(q@, step(q@, s0.acc(), b[0]), b.skip(1)));
            },
            Done::Swap { new: v, .. } => {
                stage_more(m, q, &mut s, v.all());
            },
        }
        i += 1;
    }
    assert(l.take(i as int) =~= l);
    match s.done() {
        Ok(v) => Ok(v),
        Err((e, room)) => {
            m.give(room);
            Err(e)
        },
    }
}

/// `sem::up_all`; after an error of the statement the table is as before. With what is given back.
#[verifier::spinoff_prover]
fn up_rows<M: OrderedMap>(
    m: &mut Meter<M>,
    tabs: &Vec<Tab>,
    name: &Vec<u8>,
    new: &Vec<Row>,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    st: Option<&Stage>,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<(usize, Pile<Row>), DbErr<M::Error>>)
    requires
        ready(*old(m), with_rows(db, name@, db[name@].rows)),
        tied(db),
        db_wf(db),
        tabs@.len() == 1,
        tabs@[0].name@ == name@,
        at_table(db, name@, tabs@[0].schema@, tabs@[0].head@),
        table_wf(tbl(tabs@[0].schema@, db[name@].rows)),
        name@.len() <= MAX_NAME,
        wide(new@, tabs@[0].schema@.cols.len()),
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            and_back(
                then_up(
                    up_cost(tbl(tabs@[0].schema@, db[name@].rows), name@, rows(new@), on@.act, colsof(*cs), args@),
                    up_ends(db, name@, rows(new@), on@.act, colsof(*cs), args@),
                ),
                back_most(db, name@, rows(new@), on@.act, colsof(*cs), args@, stagev(st)),
            ),
            if r is Ok { r->Ok_0.1@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        ({
            let want = up_answer(db, name@, rows(new@), on@.act, colsof(*cs), args@, stagev(st));
            match r {
                Ok((k, back)) => want matches Ok((rs, n, out)) && n == k && out == rows(back@) && ready(*final(m), with_rows(db, name@, rs)),
                Err(DbErr::Sql(e)) => want == Err::<(Seq<SRow>, nat, Seq<SRow>), SqlErr>(e) && ready(*final(m), with_rows(db, name@, db[name@].rows)),
                Err(DbErr::Store(_)) => broken(*final(m)),
            }
        }),
{
    hide(collect);
    hide(did);
    hide(table_wf);
    hide(schema_wf);
    let sc = &tabs[0].schema;
    let ghost n = name@;
    let ghost b0 = m.work();
    let (log, Ghost(sts), r) = up_loop(m, tabs, name, new, on, cs, args, Ghost(db));
    let ghost t = tbl(sc@, db[n].rows);
    let ghost c = up_cost(t, n, rows(new@), on@.act, colsof(*cs), args@);
    let ghost e = up_ends(db, n, rows(new@), on@.act, colsof(*cs), args@);
    let ghost d = with_rows(db, n, sts.last());
    let ghost b1 = m.work();
    proof {
        assert(db[n] == t);
        reveal(up_ends);
        if !(r matches Err(DbErr::Store(_))) {
            lemma_mul_step(places(log@), sc@.idx.len());
            lemma_mul_step(places(log@), 1 + sc@.idx.len());
        }
    }
    let r = match r {
        Err(DbErr::Store(x)) => return Err(DbErr::Store(x)),
        Err(DbErr::Sql(x)) => Err(x),
        Ok(k) => {
            let back = match st {
                None => {
                    let p = Pile::new();
                    assert(rows(p@) =~= Seq::empty());
                    Ok(p)
                },
                Some(q) => collect_log(m, q, new, &log),
            };
            match back {
                Err(x) => Err(x),
                Ok(back) => match crate::upend::all_tied(m, &tabs[0].head, sc, name, new, &log, Ghost(sts), Ghost(db)) {
                    Err(x) => return Err(DbErr::Store(x)),
                    Ok(true) => Ok((k, back)),
                    Ok(false) => {
                        m.give(back.free());
                        Err(SqlErr::ForeignKey)
                    },
                },
            }
        },
    };
    let ghost m2 = *m;
    match r {
        Err(x) => match undo_all(m, &tabs[0].head, sc, new, log, Ghost(sts), Ghost(n), Ghost(db)) {
            Err(x) => Err(DbErr::Store(x)),
            Ok(_) => Err(DbErr::Sql(x)),
        },
        Ok(k) => {
            forget(m, log);
            proof {
                lemma_ready_same(m2, *m, d);
            }
            Ok(k)
        },
    }
}

// ---- the statement ----

/// `sem::proposed`
#[verifier::spinoff_prover]
pub fn proposed_exec<M: OrderedMap>(m: &mut Meter<M>, sc: &Schema, src: &Stmt, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Pile<Row>, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        db[into_table(src@)].schema == sc@,
    ensures
        final(m).base() == old(m).base(),
        spent(
            old(m).work(),
            final(m).work(),
            proposed_cost(src@, args@, db),
            if r is Ok { r->Ok_0@.len() } else { 0 },
            !(r matches Err(DbErr::Store(_))),
        ),
        // rows of VALUES are in memory only once
        src@ is Insert && r is Ok ==> spent(old(m).work(), final(m).work(), free_of_charge(), r->Ok_0@.len(), true),
        match r {
            Ok(v) => same_db(*old(m), *final(m), db) && proposed(src@, args@, db) == Ok::<Seq<SRow>, SqlErr>(rows(v@)) && wide(
                v@,
                sc@.cols.len(),
            ),
            Err(DbErr::Sql(e)) => same_db(*old(m), *final(m), db) && proposed(src@, args@, db) == Err::<Seq<SRow>, SqlErr>(e),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    proof {
        reveal(proposed);
        reveal(proposed_cost);
    }
    match src {
        Stmt::Insert { table, cols, rows: rws } => {
            let Tracked(mut p) = m.take(Ghost(rws@.len()));
            let new = plan_insert_exec(sc, table, cols, rws, args, Ghost(db[table@]), Tracked(&mut p));
            m.give(Tracked(p));
            match new {
                Err(e) => Err(DbErr::Sql(e)),
                Ok(v) => Ok(v),
            }
        },
        Stmt::InsertSelect { table, cols, q } => source_exec(m, sc, table, cols, q, args, Ghost(db)),
        _ => Err(DbErr::Sql(SqlErr::Syntax)),
    }
}

proof fn lemma_name_len(db: SDb, n: Name)
    requires
        db_wf(db),
        db.dom().contains(n),
    ensures
        n.len() <= MAX_NAME,
{
    reveal(db_wf);
    reveal(stores);
}

pub fn into_exec(src: &Stmt) -> (r: Vec<u8>)
    ensures
        r@ == into_table(src@),
{
    match src {
        Stmt::Insert { table, .. } => copy_bytes(table.as_slice()),
        Stmt::InsertSelect { table, .. } => copy_bytes(table.as_slice()),
        _ => {
            let r: Vec<u8> = Vec::new();
            assert(r@ =~= Seq::empty());
            r
        },
    }
}

/// The proposed rows are put in and dropped.
#[verifier::spinoff_prover]
pub fn put_all<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, new: Pile<Row>, on: &OnConflict, cs: &Option<Vec<usize>>, args: Args, st: Option<&Stage>, Ghost(
    db,
): Ghost<SDb>) -> (r: Result<(usize, Pile<Row>), DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        db_wf(db),
        at_table(db, name@, sc@, head(true, name@)),
        table_wf(tbl(sc@, db[name@].rows)),
        wide(new@, sc@.cols.len()),
        old(m).work().held >= new@.len(),
    ensures
        final(m).base() == old(m).base(),
        ({
            let (a, b) = (old(m).work(), final(m).work());
            let c = then_up(
                up_cost(tbl(sc@, db[name@].rows), name@, rows(new@), on@.act, colsof(*cs), args@),
                up_ends(db, name@, rows(new@), on@.act, colsof(*cs), args@),
            );
            let ok = !(r matches Err(DbErr::Store(_)));
            let k = back_most(db, name@, rows(new@), on@.act, colsof(*cs), args@, stagev(st));
            let out = if r is Ok { r->Ok_0.1@.len() } else { 0 };
            &&& spent(a, Work { held: b.held + new@.len(), ..b }, and_back(c, k), out, ok)
            &&& ok ==> b.held + new@.len() == a.held + out
        }),
        match r {
            Ok((k, back)) => up_answer(db, name@, rows(new@), on@.act, colsof(*cs), args@, stagev(st)) matches Ok((rs, n, out)) && n == k && out
                == rows(back@) && ready(
                *final(m),
                with_rows(db, name@, rs),
            ),
            Err(DbErr::Sql(e)) => up_answer(db, name@, rows(new@), on@.act, colsof(*cs), args@, stagev(st)) == Err::<
                (Seq<SRow>, nat, Seq<SRow>),
                SqlErr,
            >(e) && same_db(*old(m), *final(m), db),
            Err(DbErr::Store(_)) => broken(*final(m)),
        },
{
    hide(collect);
    let ghost n = name@;
    let ghost view0 = m.view();
    proof {
        lemma_with_same(db, n);
        lemma_name_len(db, n);
    }
    let tabs = one_tab(head_exec(true, name), sc, Ghost(n), Ghost(db));
    let r = up_rows(m, &tabs, name, new.all(), on, cs, args, st, Ghost(db));
    match r {
        Err(DbErr::Store(e)) => Err(DbErr::Store(e)),
        Err(DbErr::Sql(e)) => {
            m.give(new.free());
            proof {
                lemma_stores_map(view0, m.view(), db);
            }
            Err(DbErr::Sql(e))
        },
        Ok(k) => {
            m.give(new.free());
            Ok(k)
        },
    }
}

/// An INSERT .. ON CONFLICT once its columns are known: what it does and costs.
pub proof fn lemma_bound(src: SStmt, on: SOn, cs: Option<Seq<usize>>, args: SArgs, db: SDb)
    requires
        db.dom().contains(into_table(src)),
        bind_on(db[into_table(src)], into_table(src), on, args) == Ok::<Option<Seq<usize>>, SqlErr>(cs),
    ensures
        ({
            let n = into_table(src);
            let c = proposed_cost(src, args, db);
            match proposed(src, args, db) {
                Err(e) => upsert_sem(src, on, args, db) == Err::<(SDb, nat), SqlErr>(e) && upsert_cost(src, on, args, db) == c,
                Ok(new) => {
                    let d = then_up(up_cost(db[n], n, new, on.act, cs, args), up_ends(db, n, new, on.act, cs, args));
                    &&& upsert_cost(src, on, args, db) == (Cost { peak: c.peak + new.len() + d.peak, ..then(c, d) })
                    &&& checked(upsert_sem(src, on, args, db)) == match up_checked(db, n, new, on.act, cs, args) {
                        Err(e) => Err::<(SDb, nat), SqlErr>(e),
                        Ok((rs, k)) => Ok((with_rows(db, n, rs), k)),
                    }
                },
            }
        }),
{
    reveal(upsert_sem);
    reveal(upsert_cost);
}

/// One whose ON CONFLICT does not bind.
pub proof fn lemma_not_bound(src: SStmt, on: SOn, args: SArgs, db: SDb)
    requires
        db.dom().contains(into_table(src)),
    ensures
        bind_on(db[into_table(src)], into_table(src), on, args) matches Err(e) ==> upsert_sem(src, on, args, db) == Err::<(SDb, nat), SqlErr>(e)
            && upsert_cost(src, on, args, db) == free_of_charge(),
{
    reveal(upsert_sem);
    reveal(upsert_cost);
}

/// The `k` rows that cost `c` were put in for `d`, and went.
proof fn lemma_put_bill(b0: Work, b1: Work, b2: Work, c: Cost, d: Cost, k: nat, ok: bool)
    requires
        spent(b0, b1, c, k, true),
        spent(b1, Work { held: b2.held + k, ..b2 }, and_back(d, 0), 0, ok),
        ok ==> b2.held + k == b1.held,
    ensures
        spent(b0, b2, Cost { peak: c.peak + k + d.peak, ..then(c, d) }, 0, ok),
{
}

/// The rows of an INSERT .. ON CONFLICT, which began with the bill `b0`.
#[verifier::spinoff_prover]
fn put_proposed<M: OrderedMap>(
    m: &mut Meter<M>,
    name: &Vec<u8>,
    sc: Schema,
    new: Pile<Row>,
    Ghost(sv): Ghost<SStmt>,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(db): Ghost<SDb>,
    Ghost(b0): Ghost<Work>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        name@ == into_table(sv),
        at_table(db, name@, sc@, head(true, name@)),
        bind_on(db[name@], name@, on@, args@) == Ok::<Option<Seq<usize>>, SqlErr>(colsof(*cs)),
        proposed(sv, args@, db) == Ok::<Seq<SRow>, SqlErr>(rows(new@)),
        wide(new@, sc@.cols.len()),
        spent(b0, old(m).work(), proposed_cost(sv, args@, db), new@.len(), true),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(checked(upsert_sem(sv, on@, args@, db))), r),
        spent(b0, final(m).work(), upsert_cost(sv, on@, args@, db), 0, !(r matches Err(DbErr::Store(_)))),
{
    let ghost n = name@;
    proof {
        lemma_bound(sv, on@, colsof(*cs), args@, db);
        assert(rows(new@).len() == new@.len());
    }
    proof {
        lemma_at_table(*m, db, n);
    }
    let ghost b1 = m.work();
    let ghost k = new@.len();
    let ghost c = proposed_cost(sv, args@, db);
    let ghost d = then_up(
        up_cost(db[n], n, rows(new@), on@.act, colsof(*cs), args@),
        up_ends(db, n, rows(new@), on@.act, colsof(*cs), args@),
    );
    let r = put_all(m, name, sc, new, on, cs, args, None, Ghost(db));
    proof {
        lemma_put_bill(b0, b1, m.work(), c, d, k, !(r matches Err(DbErr::Store(_))));
    }
    match r {
        Ok((k, _)) => Ok(Out::Count(k as u64)),
        Err(e) => Err(e),
    }
}

/// INSERT .. ON CONFLICT once its columns are known.
fn upsert_bound<M: OrderedMap>(
    m: &mut Meter<M>,
    name: &Vec<u8>,
    sc: Schema,
    src: &Stmt,
    on: &OnConflict,
    cs: &Option<Vec<usize>>,
    args: Args,
    Ghost(db): Ghost<SDb>,
) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
        name@ == into_table(src@),
        at_table(db, name@, sc@, head(true, name@)),
        bind_on(db[name@], name@, on@, args@) == Ok::<Option<Seq<usize>>, SqlErr>(colsof(*cs)),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(checked(upsert_sem(src@, on@, args@, db))), r),
        spent(old(m).work(), final(m).work(), upsert_cost(src@, on@, args@, db), 0, !(r matches Err(DbErr::Store(_)))),
{
    let ghost sv = src@;
    let ghost b0 = m.work();
    proof {
        lemma_bound(sv, on@, colsof(*cs), args@, db);
    }
    let new = match proposed_exec(m, &sc, src, args, Ghost(db)) {
        Err(e) => return Err(e),
        Ok(x) => x,
    };
    put_proposed(m, name, sc, new, Ghost(sv), on, cs, args, Ghost(db), Ghost(b0))
}

/// INSERT .. ON CONFLICT with the schema at hand.
#[verifier::spinoff_prover]
fn upsert_into<M: OrderedMap>(m: &mut Meter<M>, name: &Vec<u8>, sc: Schema, src: &Stmt, on: &OnConflict, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<
    Out,
    DbErr<M::Error>,
>)
    requires
        ready(*old(m), db),
        tied(db),
        name@ == into_table(src@),
        at_table(db, name@, sc@, head(true, name@)),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, out_count(checked(upsert_sem(src@, on@, args@, db))), r),
        spent(old(m).work(), final(m).work(), upsert_cost(src@, on@, args@, db), 0, !(r matches Err(DbErr::Store(_)))),
{
    let ghost sv = src@;
    let ghost n = name@;
    let cs = match bind_on_exec(&sc, name, on, args, Ghost(db[n])) {
        Err(e) => {
            proof {
                lemma_not_bound(sv, on@, args@, db);
            }
            return Err(DbErr::Sql(e));
        },
        Ok(x) => x,
    };
    upsert_bound(m, name, sc, src, on, &cs, args, Ghost(db))
}

proof fn lemma_upsert_nowhere(src: SStmt, on: SOn, args: SArgs, db: SDb)
    ensures
        !db.dom().contains(into_table(src)) ==> upsert_sem(src, on, args, db) == Err::<(SDb, nat), SqlErr>(SqlErr::NoSuchTable),
{
    reveal(upsert_sem);
}

#[verifier::spinoff_prover]
pub fn exec_upsert<M: OrderedMap>(m: &mut Meter<M>, src: &Box<Stmt>, on: &OnConflict, args: Args, Ghost(db): Ghost<SDb>) -> (r: Result<Out, DbErr<M::Error>>)
    requires
        ready(*old(m), db),
        tied(db),
    ensures
        final(m).base() == old(m).base(),
        ran(*old(m), *final(m), db, sem_one(SStmt::Upsert { src: Box::new(stmtv(**src)), on: on@ }, args@, db), r),
        paid(old(m).work(), final(m).work(), cost_one(SStmt::Upsert { src: Box::new(stmtv(**src)), on: on@ }, args@, db), r),
{
    hide(sem_one);
    let ghost sv = src@;
    let ghost n = into_table(sv);
    proof {
        lemma_cost_upsert(sv, on@, args@, db);
        lemma_sem_upsert(sv, on@, args@, db);
        lemma_upsert_nowhere(sv, on@, args@, db);
    }
    let name = into_exec(src);
    let sc = match need_schema(m, &name, Ghost(db)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    upsert_into(m, &name, sc, src, on, args, Ghost(db))
}

} // verus!
