//! What INSERT and UPDATE compute before they touch the store, proved equal to `sem::plan_insert` and `sem::bind_update`.
use crate::ast::*;
use crate::bind::*;
use crate::eval::*;
use crate::schema::*;
use crate::sem::*;
use crate::sort::*;
#[cfg(verus_only)]
use crate::val::*;
use crate::values::*;
use crate::meter::Room;
use crate::pile::*;
use vstd::prelude::*;

verus! {

pub open spec fn rexprs(s: Seq<&PExpr>) -> Seq<SExpr> {
    s.map_values(|e: &PExpr| ev(*e))
}

pub open spec fn rvss(s: Seq<Vec<XExpr>>) -> Seq<Seq<SRExpr>> {
    s.map_values(|e: Vec<XExpr>| rvs(e@))
}

pub fn copy_expr<'a>(e: &XExpr<'a>) -> (r: XExpr<'a>)
    ensures
        rv(r) == rv(*e),
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v.copy()),
        RExpr::Col(i) => RExpr::Col(*i),
        RExpr::Not(x) => RExpr::Not(Box::new(copy_expr(x))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(copy_expr(x))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(copy_expr(x))),
        RExpr::Bin(o, l, r) => RExpr::Bin(*o, Box::new(copy_expr(l)), Box::new(copy_expr(r))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(copy_expr(c)), Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(*f, Box::new(copy_expr(c)), Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        RExpr::Fun(f, x) => RExpr::Fun(*f, Box::new(copy_expr(x))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(copy_expr(x)), *vs),
    }
}

proof fn lemma_bind_vals_err(es: Seq<SExpr>, cols: Seq<usize>, tc: Seq<SCol>, cx: Cx, i: int)
    requires
        0 < i <= es.len(),
        bind_vals(es.take(i), cols, tc, cx) is Err,
    ensures
        bind_vals(es, cols, tc, cx) == bind_vals(es.take(i), cols, tc, cx),
    decreases es.len(),
{
    if i == es.len() {
        assert(es.take(i) =~= es);
    } else {
        assert(es.drop_last().take(i) =~= es.take(i));
        lemma_bind_vals_err(es.drop_last(), cols, tc, cx, i);
    }
}

fn bind_vals_exec<'a>(es: &Vec<&PExpr>, cols: &Vec<usize>, tc: &Vec<Col>, cx: &Env<'_, 'a>) -> (r: Result<Vec<XExpr<'a>>, SqlErr>)
    requires
        es@.len() == cols@.len(),
        forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
    ensures
        match r {
            Ok(v) => bind_vals(rexprs(es@), cols@, colsv(tc@), cx@) == Ok::<Seq<SRExpr>, SqlErr>(rvs(v@)) && v@.len()
                == es@.len(),
            Err(e) => bind_vals(rexprs(es@), cols@, colsv(tc@), cx@) == Err::<Seq<SRExpr>, SqlErr>(e),
        },
{
    let ghost w = rexprs(es@);
    let mut out: Vec<XExpr> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(rvs(out@) =~= Seq::empty());
    while i < es.len()
        invariant
            i <= es@.len(),
            es@.len() == cols@.len(),
            forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
            w == rexprs(es@),
            out@.len() == i,
            bind_vals(w.take(i as int), cols@, colsv(tc@), cx@) == Ok::<Seq<SRExpr>, SqlErr>(rvs(out@)),
        decreases es@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == ev(*es@[i as int]));
        assert(colsv(tc@)[cols@[i as int] as int] == tc@[cols@[i as int] as int]@);
        let mut none: Vec<Agg> = Vec::new();
        assert(aggsv(none@) =~= Seq::empty());
        match bind_as_exec(es[i], cx, &mut none, tc[cols[i]].ty) {
            Err(e) => {
                proof {
                    lemma_bind_vals_err(w, cols@, colsv(tc@), cx@, i + 1);
                }
                return Err(e);
            },
            Ok((b, _)) => {
                let ghost prev = out@;
                out.push(b);
                assert(rvs(out@) =~= rvs(prev).push(rv(b)));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

pub open spec fn rowsv(s: Seq<Vec<PExpr>>) -> Seq<Seq<SExpr>> {
    s.map_values(|r: Vec<PExpr>| exprs(r@))
}

proof fn lemma_bind_rows_err(rs: Seq<Seq<SExpr>>, cols: Seq<usize>, tc: Seq<SCol>, cx: Cx, i: int)
    requires
        0 < i <= rs.len(),
        bind_rows(rs.take(i), cols, tc, cx) is Err,
    ensures
        bind_rows(rs, cols, tc, cx) == bind_rows(rs.take(i), cols, tc, cx),
    decreases rs.len(),
{
    if i == rs.len() {
        assert(rs.take(i) =~= rs);
    } else {
        assert(rs.drop_last().take(i) =~= rs.take(i));
        lemma_bind_rows_err(rs.drop_last(), cols, tc, cx, i);
    }
}

fn refs<'a>(es: &'a Vec<PExpr>) -> (r: Vec<&'a PExpr>)
    ensures
        rexprs(r@) == exprs(es@),
{
    let mut out: Vec<&'a PExpr> = Vec::with_capacity(es.len());
    let mut i = 0;
    while i < es.len()
        invariant
            i <= es@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> *(#[trigger] out@[j]) == es@[j],
        decreases es@.len() - i,
    {
        out.push(&es[i]);
        i += 1;
    }
    assert(rexprs(out@) =~= exprs(es@));
    out
}

fn bind_rows_exec<'a>(rs: &Vec<Vec<PExpr>>, cols: &Vec<usize>, tc: &Vec<Col>, cx: &Env<'_, 'a>) -> (r: Result<Vec<Vec<XExpr<'a>>>, SqlErr>)
    requires
        forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
    ensures
        match r {
            Ok(v) => bind_rows(rowsv(rs@), cols@, colsv(tc@), cx@) == Ok::<Seq<Seq<SRExpr>>, SqlErr>(rvss(v@)) && (forall|
                i: int,
            |
                0 <= i < v@.len() ==> (#[trigger] v@[i])@.len() == cols@.len()) && v@.len() == rs@.len(),
            Err(e) => bind_rows(rowsv(rs@), cols@, colsv(tc@), cx@) == Err::<Seq<Seq<SRExpr>>, SqlErr>(e),
        },
{
    let ghost w = rowsv(rs@);
    let mut out: Vec<Vec<XExpr>> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(rvss(out@) =~= Seq::empty());
    while i < rs.len()
        invariant
            i <= rs@.len(),
            forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
            w == rowsv(rs@),
            out@.len() == i,
            forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i])@.len() == cols@.len(),
            bind_rows(w.take(i as int), cols@, colsv(tc@), cx@) == Ok::<Seq<Seq<SRExpr>>, SqlErr>(rvss(out@)),
        decreases rs@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == exprs(rs@[i as int]@));
        if rs[i].len() != cols.len() {
            proof {
                lemma_bind_rows_err(w, cols@, colsv(tc@), cx@, i + 1);
            }
            return Err(SqlErr::WrongCount);
        }
        let es = refs(&rs[i]);
        assert(rexprs(es@).len() == exprs(rs@[i as int]@).len());
        match bind_vals_exec(&es, cols, tc, cx) {
            Err(e) => {
                proof {
                    lemma_bind_rows_err(w, cols@, colsv(tc@), cx@, i + 1);
                }
                return Err(e);
            },
            Ok(b) => {
                let ghost prev = out@;
                out.push(b);
                assert(rvss(out@) =~= rvss(prev).push(rvs(b@)));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

proof fn lemma_eval_rows_err(rs: Seq<Seq<SRExpr>>, i: int)
    requires
        0 < i <= rs.len(),
        eval_rows(rs.take(i)) is Err,
    ensures
        eval_rows(rs) == eval_rows(rs.take(i)),
    decreases rs.len(),
{
    if i == rs.len() {
        assert(rs.take(i) =~= rs);
    } else {
        assert(rs.drop_last().take(i) =~= rs.take(i));
        lemma_eval_rows_err(rs.drop_last(), i);
    }
}

/// What a column not named becomes: itself (UPDATE), or its DEFAULT (INSERT).
pub open spec fn rest_of(defs: Option<&Vec<Col>>, j: int) -> SRExpr {
    match defs {
        None => RExpr::Col(j as usize),
        Some(cs) => RExpr::Lit(colsv(cs@)[j].default),
    }
}

/// `sem::place`
fn place_exec<'a>(cols: &Vec<usize>, es: &Vec<XExpr<'a>>, n: usize, defs: Option<&Vec<Col>>, Ghost(rest): Ghost<spec_fn(int) -> SRExpr>) -> (r: Vec<
    XExpr<'a>,
>)
    requires
        es@.len() == cols@.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] rest(j) == rest_of(defs, j),
        defs matches Some(cs) ==> cs@.len() == n,
    ensures
        rvs(r@) == place(cols@, rvs(es@), n as nat, rest),
        r@.len() == n,
{
    let ghost w = place(cols@, rvs(es@), n as nat, rest);
    let mut out: Vec<XExpr> = Vec::new();
    let mut j = 0;
    while j < n
        invariant
            j <= n,
            es@.len() == cols@.len(),
            defs matches Some(cs) ==> cs@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] rest(j) == rest_of(defs, j),
            w == place(cols@, rvs(es@), n as nat, rest),
            out@.len() == j,
            forall|i: int| 0 <= i < j ==> rv(#[trigger] out@[i]) == w[i],
        decreases n - j,
    {
        let p = pos_of_exec(cols, j);
        assert(rest(j as int) == rest(j as int));
        let e: XExpr = if p < cols.len() {
            copy_expr(&es[p])
        } else {
            match defs {
                None => RExpr::Col(j),
                Some(cs) => RExpr::Lit(cs[j].default.copy()),
            }
        };
        assert(rv(e) == w[j as int]);
        out.push(e);
        j += 1;
    }
    assert(rvs(out@) =~= w);
    out
}

/// `sem::target_cols`
pub fn target_exec(sc: &Schema, name: &Vec<u8>, cols: &Vec<Vec<u8>>) -> (r: Result<Vec<usize>, SqlErr>)
    ensures
        match r {
            Ok(v) => target_cols(sc@, name@, names(cols@)) == Ok::<Seq<usize>, SqlErr>(v@) && forall|i: int|
                0 <= i < v@.len() ==> #[trigger] v@[i] < sc@.cols.len(),
            Err(e) => target_cols(sc@, name@, names(cols@)) == Err::<Seq<usize>, SqlErr>(e),
        },
{
    let n = sc.cols.len();
    if cols.len() == 0 {
        let mut v: Vec<usize> = Vec::new();
        let mut i = 0;
        while i < n
            invariant
                i <= n,
                v@.len() == i,
                forall|j: int| 0 <= j < i ==> v@[j] == j,
            decreases n - i,
        {
            v.push(i);
            i += 1;
        }
        assert(v@ =~= all_cols(n as nat));
        Ok(v)
    } else {
        let mut scope: Vec<ScopeCol> = Vec::new();
        push_scope(&mut scope, name, &sc.cols);
        assert(scopev(scope@) =~= scope_of(name@, colsv(sc.cols@)));
        assert(scope@.len() == scopev(scope@).len());
        let ns = name_refs(cols);
        bind_cols_exec(&scope, &ns)
    }
}

/// `sem::fit_all`
pub fn fit_all_exec(tys: &Vec<Option<Ty>>, cols: &Vec<usize>, tc: &Vec<Col>) -> (r: bool)
    requires
        tys@.len() == cols@.len(),
        forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
    ensures
        r == fit_all(tys@, cols@, colsv(tc@)),
{
    let mut i = 0;
    while i < tys.len()
        invariant
            i <= tys@.len(),
            tys@.len() == cols@.len(),
            forall|i: int| 0 <= i < cols@.len() ==> #[trigger] cols@[i] < tc@.len(),
            forall|j: int| 0 <= j < i ==> fits(#[trigger] tys@[j], colsv(tc@)[cols@[j] as int].ty),
        decreases tys@.len() - i,
    {
        assert(colsv(tc@)[cols@[i as int] as int] == tc@[cols@[i as int] as int]@);
        if !fits_exec(tys[i], tc[cols[i]].ty) {
            return false;
        }
        i += 1;
    }
    true
}

/// `sem::filled`
fn filled_exec(cols: &Vec<usize>, r: &Row, tc: &Vec<Col>) -> (x: Row)
    ensures
        vals(x@) == filled(cols@, vals(r@), colsv(tc@)),
        x@.len() == tc@.len(),
{
    let ghost want = filled(cols@, vals(r@), colsv(tc@));
    let mut out: Row = Vec::new();
    let mut j = 0;
    while j < tc.len()
        invariant
            j <= tc@.len(),
            out@.len() == j,
            want == filled(cols@, vals(r@), colsv(tc@)),
            forall|i: int| 0 <= i < j ==> (#[trigger] out@[i])@ == want[i],
        decreases tc@.len() - j,
    {
        let p = pos_of_exec(cols, j);
        let v = if p < cols.len() {
            if p < r.len() {
                r[p].copy()
            } else {
                crate::val::Val::Null
            }
        } else {
            tc[j].default.copy()
        };
        assert(v@ == want[j as int]);
        out.push(v);
        j += 1;
    }
    assert(vals(out@) =~= want);
    out
}

/// Each row becomes `sem::filled`, in its place.
pub fn fill_all(ws: &mut Pile<Row>, cols: &Vec<usize>, tc: &Vec<Col>)
    ensures
        rows(final(ws)@) == rows(old(ws)@).map_values(|r: SRow| filled(cols@, r, colsv(tc@))),
        final(ws)@.len() == old(ws)@.len(),
        wide(final(ws)@, tc@.len()),
{
    let ghost was = ws@;
    let mut i = 0;
    while i < ws.len()
        invariant
            i <= ws@.len(),
            ws@.len() == was.len(),
            forall|j: int| 0 <= j < i ==> vals((#[trigger] ws@[j])@) == filled(cols@, vals(was[j]@), colsv(tc@)) && ws@[j]@.len() == tc@.len(),
            forall|j: int| i <= j < was.len() ==> #[trigger] ws@[j] == was[j],
        decreases ws@.len() - i,
    {
        let x = filled_exec(cols, ws.at(i), tc);
        ws.set(i, x);
        i += 1;
    }
    assert(rows(ws@) =~= rows(was).map_values(|r: SRow| filled(cols@, r, colsv(tc@))));
}

/// `sem::plan_insert`: the rows to insert.
pub fn plan_insert_exec(sc: &Schema, name: &Vec<u8>, cols: &Vec<Vec<u8>>, rws: &Vec<Vec<PExpr>>, args: Args, Ghost(t): Ghost<
    STable,
>, Tracked(p): Tracked<&mut Room>) -> (r: Result<Pile<Row>, SqlErr>)
    requires
        old(p).n() >= rws@.len(),
        t.schema == sc@,
    ensures
        final(p).n() == old(p).n() - if r is Ok { r->Ok_0@.len() } else { 0 },
        r matches Ok(v) ==> v@.len() == rws@.len(),
        match r {
            Ok(v) => plan_insert(t, name@, names(cols@), rowsv(rws@), args@) == Ok::<Seq<SRow>, SqlErr>(rows(v@))
                && wide(v@, sc@.cols.len()),
            Err(e) => plan_insert(t, name@, names(cols@), rowsv(rws@), args@) == Err::<Seq<SRow>, SqlErr>(e),
        },
{
    proof {
        reveal(plan_insert);
    }
    let n = sc.cols.len();
    let cs = target_exec(sc, name, cols)?;
    let none: Vec<ScopeCol> = Vec::new();
    assert(scopev(none@) =~= Seq::empty());
    let env = Env { scope: &none, args, group: None, cols: None };
    let bound = bind_rows_exec(rws, &cs, &sc.cols, &env)?;
    let ghost rest = |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(sc@.cols[j].default);
    let ghost w = rvss(bound@).map_values(|es: Seq<SRExpr>| place(cs@, es, n as nat, rest));
    let ghost want = plan_insert(t, name@, names(cols@), rowsv(rws@), args@);
    assert(want == eval_rows(w));
    let mut out: Pile<Row> = Pile::new();
    let empty: Row = Vec::new();
    assert(vals(empty@) =~= Seq::empty());
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    assert(rows(out@) =~= Seq::empty());
    while i < bound.len()
        invariant
            n == sc.cols@.len(),
            i <= bound@.len(),
            bound@.len() == rws@.len(),
            old(p).n() >= rws@.len(),
            out@.len() == i,
            p.n() == old(p).n() - i,
            want == plan_insert(t, name@, names(cols@), rowsv(rws@), args@),
            want == eval_rows(w),
            vals(empty@) == Seq::<SVal>::empty(),
            forall|i: int| 0 <= i < bound@.len() ==> (#[trigger] bound@[i])@.len() == cs@.len(),
            rest == |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Lit(sc@.cols[j].default),
            w == rvss(bound@).map_values(|es: Seq<SRExpr>| place(cs@, es, n as nat, rest)),
            wide(out@, n as nat),
            eval_rows(w.take(i as int)) == Ok::<Seq<SRow>, SqlErr>(rows(out@)),
        decreases bound@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(rvss(bound@)[i as int] == rvs(bound@[i as int]@));
        assert(w.take(i + 1).last() == place(cs@, rvs(bound@[i as int]@), n as nat, rest));
        let es = place_exec(&cs, &bound[i], n, Some(&sc.cols), Ghost(rest));
        match eval_all_exec(&es, &empty) {
            Err(e) => {
                proof {
                    lemma_eval_rows_err(w, i + 1);
                }
                let Tracked(q) = out.free();
                proof {
                    p.join(q);
                }
                return Err(e);
            },
            Ok(r) => {
                proof {
                    crate::stage::lemma_eval_all_len(rvs(es@), Seq::empty());
                }
                let ghost prev = out@;
                out.push(r, Tracked(p));
                assert(rows(out@) =~= rows(prev).push(vals(r@)));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

pub fn name_refs<'a>(ns: &'a Vec<Vec<u8>>) -> (r: Vec<&'a Vec<u8>>)
    ensures
        rnames(r@) == names(ns@),
{
    let mut out: Vec<&'a Vec<u8>> = Vec::with_capacity(ns.len());
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == ns@[j]@,
        decreases ns@.len() - i,
    {
        out.push(&ns[i]);
        i += 1;
    }
    assert(rnames(out@) =~= names(ns@));
    out
}

pub open spec fn setsv(s: Seq<SetItem>) -> Seq<SSetItem> {
    s.map_values(|x: SetItem| x@)
}

/// `sem::bind_update`.
pub fn bind_update_exec<'a>(sc: &Schema, name: &Vec<u8>, sets: &Vec<SetItem>, wher: &Option<PExpr>, args: Args<'a>, Ghost(t): Ghost<
    STable,
>) -> (r: Result<(XExpr<'a>, Vec<XExpr<'a>>), SqlErr>)
    requires
        t.schema == sc@,
    ensures
        match r {
            Ok((p, out)) => bind_update(t, name@, setsv(sets@), oev(*wher), args@) == Ok::<(SRExpr, Seq<SRExpr>), SqlErr>(
                (rv(p), rvs(out@)),
            ) && out@.len() == sc@.cols.len(),
            Err(e) => bind_update(t, name@, setsv(sets@), oev(*wher), args@) == Err::<(SRExpr, Seq<SRExpr>), SqlErr>(e),
        },
{
    bind_change_exec(sc, name, sets, wher, args, None, Ghost(t))
}

/// The hidden columns, if any.
pub open spec fn hiddenv(cols: Option<&Vec<Hidden>>) -> Seq<Hidden> {
    match cols {
        Some(c) => c@,
        None => Seq::empty(),
    }
}

/// `sem::bind_change`
pub fn bind_change_exec<'a>(sc: &Schema, name: &Vec<u8>, sets: &Vec<SetItem>, wher: &Option<PExpr>, args: Args<'a>, cols: Option<&Vec<Hidden>>, Ghost(t): Ghost<
    STable,
>) -> (r: Result<(XExpr<'a>, Vec<XExpr<'a>>), SqlErr>)
    requires
        t.schema == sc@,
    ensures
        match r {
            Ok((p, out)) => bind_change(t, name@, setsv(sets@), oev(*wher), args@, hiddenv(cols)) == Ok::<(SRExpr, Seq<SRExpr>), SqlErr>(
                (rv(p), rvs(out@)),
            ) && out@.len() == sc@.cols.len(),
            Err(e) => bind_change(t, name@, setsv(sets@), oev(*wher), args@, hiddenv(cols)) == Err::<(SRExpr, Seq<SRExpr>), SqlErr>(e),
        },
{
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, name, &sc.cols);
    assert(scopev(scope@) =~= scope_of(name@, colsv(sc.cols@)));
    assert(scope@.len() == scopev(scope@).len());
    let mut ns: Vec<&Vec<u8>> = Vec::new();
    let mut es: Vec<&PExpr> = Vec::new();
    let mut i = 0;
    while i < sets.len()
        invariant
            i <= sets@.len(),
            ns@.len() == i,
            es@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] ns@[j])@ == sets@[j].name@,
            forall|j: int| 0 <= j < i ==> *(#[trigger] es@[j]) == sets@[j].e,
        decreases sets@.len() - i,
    {
        ns.push(&sets[i].name);
        es.push(&sets[i].e);
        i += 1;
    }
    assert(rnames(ns@) =~= setsv(sets@).map_values(|s: SSetItem| s.name));
    assert(rexprs(es@) =~= setsv(sets@).map_values(|s: SSetItem| s.e));
    let env = Env { scope: &scope, args, group: None, cols };
    let cs = bind_cols_exec(&scope, &ns)?;
    let vs = bind_vals_exec(&es, &cs, &sc.cols, &env)?;
    let p = bind_plain(wher, &env)?;
    let ghost rest = |j: int| RExpr::<Seq<u8>, Seq<SVal>>::Col(j as usize);
    let out = place_exec(&cs, &vs, sc.cols.len(), None, Ghost(rest));
    Ok((p, out))
}

} // verus!
