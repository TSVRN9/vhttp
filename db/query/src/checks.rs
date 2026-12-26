//! CHECK: the conditions of a table on each of its rows, in the schema and in the schema's row (`layout::expr_row`).
use crate::ast::*;
use crate::bind::*;
use crate::eval::*;
#[cfg(verus_only)]
use crate::layout::*;
use crate::plan::cols_below_exec;
use crate::sort::Row;
use crate::schema::*;
use crate::sem::*;
#[cfg(verus_only)]
use crate::syn::lemma_assoc;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

// ---- a row with a column more or less ----

pub proof fn lemma_below_more(e: SRExpr, n: int)
    requires
        cols_below(e, n),
    ensures
        cols_below(e, n + 1),
    decreases e,
{
    match e {
        RExpr::Lit(_) | RExpr::Col(_) => {},
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => lemma_below_more(*x, n),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => {
            lemma_below_more(*l, n);
            lemma_below_more(*r, n);
        },
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => {
            lemma_below_more(*c, n);
            lemma_below_more(*l, n);
            lemma_below_more(*r, n);
        },
    }
}

proof fn lemma_eval_push(e: SRExpr, r: SRow, d: SVal)
    requires
        cols_below(e, r.len() as int),
    ensures
        eval(e, r.push(d)) == eval(e, r),
    decreases e,
{
    match e {
        RExpr::Lit(_) | RExpr::Col(_) => {},
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => lemma_eval_push(*x, r, d),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => {
            lemma_eval_push(*a, r, d);
            lemma_eval_push(*b, r, d);
        },
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => {
            lemma_eval_push(*c, r, d);
            lemma_eval_push(*a, r, d);
            lemma_eval_push(*b, r, d);
        },
    }
}

pub proof fn lemma_checks_push(cs: Seq<SRExpr>, r: SRow, d: SVal)
    requires
        forall|i: int| 0 <= i < cs.len() ==> check_wf(#[trigger] cs[i], r.len()),
    ensures
        check_all(cs, r.push(d)) == check_all(cs, r),
    decreases cs.len(),
{
    hide(eval);
    reveal(check_all);
    if cs.len() > 0 {
        let c = cs.drop_last();
        assert forall|i: int| 0 <= i < c.len() implies check_wf(#[trigger] c[i], r.len()) by {
            assert(c[i] == cs[i]);
        }
        lemma_checks_push(c, r, d);
        assert(check_wf(cs[cs.len() - 1], r.len()));
        lemma_eval_push(cs.last(), r, d);
    }
}

proof fn lemma_less_expr(e: SRExpr, n: nat, p: int)
    requires
        check_wf(e, n),
        !reads_col(e, p),
        0 <= p < n,
        n <= MAX_COLS,
    ensures
        check_wf(less_expr(e, p), (n - 1) as nat),
    decreases e,
{
    match e {
        RExpr::Lit(_) | RExpr::Col(_) => {},
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => lemma_less_expr(*x, n, p),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => {
            lemma_less_expr(*a, n, p);
            lemma_less_expr(*b, n, p);
        },
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => {
            lemma_less_expr(*c, n, p);
            lemma_less_expr(*a, n, p);
            lemma_less_expr(*b, n, p);
        },
    }
}

proof fn lemma_less_eval(e: SRExpr, r: SRow, p: int)
    requires
        cols_below(e, r.len() as int),
        !reads_col(e, p),
        0 <= p < r.len(),
    ensures
        eval(less_expr(e, p), r.remove(p)) == eval(e, r),
    decreases e,
{
    match e {
        RExpr::Lit(_) | RExpr::Col(_) => {},
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => lemma_less_eval(*x, r, p),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => {
            lemma_less_eval(*a, r, p);
            lemma_less_eval(*b, r, p);
        },
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => {
            lemma_less_eval(*c, r, p);
            lemma_less_eval(*a, r, p);
            lemma_less_eval(*b, r, p);
        },
    }
}

pub proof fn lemma_less_checks_wf(cs: Seq<SRExpr>, n: nat, p: int)
    requires
        forall|i: int| 0 <= i < cs.len() ==> check_wf(#[trigger] cs[i], n),
        0 <= p < n,
        n <= MAX_COLS,
    ensures
        forall|i: int| 0 <= i < less_checks(cs, p).len() ==> check_wf(#[trigger] less_checks(cs, p)[i], (n - 1) as nat),
    decreases cs.len(),
{
    hide(check_wf);
    if cs.len() > 0 {
        let c = cs.drop_last();
        assert forall|i: int| 0 <= i < c.len() implies check_wf(#[trigger] c[i], n) by {
            assert(c[i] == cs[i]);
        }
        lemma_less_checks_wf(c, n, p);
        assert(check_wf(cs[cs.len() - 1], n));
        if !reads_col(cs.last(), p) {
            lemma_less_expr(cs.last(), n, p);
        }
        let l = less_checks(cs, p);
        assert forall|i: int| 0 <= i < l.len() implies check_wf(#[trigger] l[i], (n - 1) as nat) by {
            if i < less_checks(c, p).len() {
                assert(l[i] == less_checks(c, p)[i]);
            }
        }
    }
}

/// The CHECKs that stay say the same of a row.
pub proof fn lemma_less_checks(cs: Seq<SRExpr>, r: SRow, p: int)
    requires
        forall|i: int| 0 <= i < cs.len() ==> check_wf(#[trigger] cs[i], r.len()),
        check_all(cs, r) is Ok,
        0 <= p < r.len(),
    ensures
        check_all(less_checks(cs, p), r.remove(p)) is Ok,
    decreases cs.len(),
{
    hide(eval);
    reveal(check_all);
    if cs.len() > 0 {
        let c = cs.drop_last();
        let l = less_checks(c, p);
        assert forall|i: int| 0 <= i < c.len() implies check_wf(#[trigger] c[i], r.len()) by {
            assert(c[i] == cs[i]);
        }
        lemma_less_checks(c, r, p);
        assert(check_wf(cs[cs.len() - 1], r.len()));
        if !reads_col(cs.last(), p) {
            lemma_less_eval(cs.last(), r, p);
            assert(l.push(less_expr(cs.last(), p)).drop_last() =~= l);
        }
    }
}

pub proof fn lemma_add_checks(sc: SSchema, es: Seq<SExpr>)
    requires
        schema_wf(sc),
    ensures
        add_checks(sc, es) matches Ok(s) ==> schema_wf(s) && s.cols == sc.cols,
    decreases es.len(),
{
    hide(bind_as);
    hide(check_wf);
    hide(idx_wf);
    if es.len() > 0 {
        lemma_add_checks(sc, es.drop_last());
        if let Ok(s) = add_checks(sc, es.drop_last()) {
            if let Ok(c) = make_check(sc.cols, es.last()) {
                let t = s.checks.push(c);
                assert forall|i: int| 0 <= i < t.len() implies check_wf(#[trigger] t[i], s.cols.len()) by {
                    if i < s.checks.len() {
                        assert(t[i] == s.checks[i]);
                    }
                }
            }
        }
    }
}

// ---- in code ----

/// `e` without anything of the statement it came with, if it has no list of values.
fn own(e: &XExpr) -> (r: Option<CExpr>)
    ensures
        match r {
            Some(c) => rv(c) == rv(*e) && !has_among(rv(*e)),
            None => has_among(rv(*e)),
        },
    decreases e,
{
    Some(
        match e {
            RExpr::Lit(v) => RExpr::Lit(v.copy()),
            RExpr::Col(i) => RExpr::Col(*i),
            RExpr::Not(x) => RExpr::Not(Box::new(own(x)?)),
            RExpr::Neg(x) => RExpr::Neg(Box::new(own(x)?)),
            RExpr::IsNull(x) => RExpr::IsNull(Box::new(own(x)?)),
            RExpr::Bin(o, a, b) => RExpr::Bin(*o, Box::new(own(a)?), Box::new(own(b)?)),
            RExpr::If(c, a, b) => RExpr::If(Box::new(own(c)?), Box::new(own(a)?), Box::new(own(b)?)),
            RExpr::Fun3(f, c, a, b) => RExpr::Fun3(*f, Box::new(own(c)?), Box::new(own(a)?), Box::new(own(b)?)),
            RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(own(a)?), Box::new(own(b)?)),
            RExpr::Fun(f, x) => RExpr::Fun(*f, Box::new(own(x)?)),
            RExpr::Among(_, _) => return None,
        },
    )
}

/// `sem::make_check`
fn make_check_exec(cols: &Vec<Col>, e: &PExpr) -> (r: Result<CExpr, SqlErr>)
    ensures
        match r {
            Ok(c) => make_check(colsv(cols@), ev(*e)) == Ok::<SRExpr, SqlErr>(rv(c)),
            Err(x) => make_check(colsv(cols@), ev(*e)) == Err::<SRExpr, SqlErr>(x),
        },
{
    hide(bind_as);
    hide(cols_below);
    let name: Vec<u8> = Vec::new();
    let mut scope: Vec<ScopeCol> = Vec::new();
    push_scope(&mut scope, &name, cols);
    let params: Vec<Value> = Vec::new();
    let subs: Vec<Sub> = Vec::new();
    let cx = Env { scope: &scope, args: Args { params: &params, subs: &subs, outer: None }, group: None, cols: None };
    let mut aggs: Vec<Agg> = Vec::new();
    proof {
        assert(name@ =~= Seq::empty());
        assert(scopev(scope@) =~= scope_of(Seq::empty(), colsv(cols@)));
        assert(vals(params@) =~= Seq::empty());
        assert(subsv(subs@) =~= Seq::empty());
        assert(aggsv(aggs@) =~= Seq::empty());
        assert(cx@ == Cx { scope: scope_of(Seq::empty(), colsv(cols@)), args: no_subs(Seq::empty()), group: None, cols: Seq::empty() });
    }
    let (b, _) = bind_as_exec(e, &cx, &mut aggs, Ty::Bool)?;
    if !cols_below_exec(&b, cols.len()) {
        return Err(SqlErr::Syntax);
    }
    match own(&b) {
        Some(c) => Ok(c),
        None => Err(SqlErr::Syntax),
    }
}

pub open spec fn rexprs(s: Seq<&PExpr>) -> Seq<SExpr> {
    s.map_values(|e: &PExpr| ev(*e))
}

fn push_items<'a>(out: &mut Vec<&'a PExpr>, cs: &'a Vec<ColItem>)
    ensures
        rexprs(final(out)@) == rexprs(old(out)@) + item_checks(items(cs@)),
{
    let ghost w = items(cs@);
    let ghost o = rexprs(out@);
    let mut i = 0;
    assert(o + item_checks(w.take(0)) =~= o);
    while i < cs.len()
        invariant
            i <= cs@.len(),
            w == items(cs@),
            rexprs(out@) == o + item_checks(w.take(i as int)),
        decreases cs@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cs@[i as int]@);
        if let ColItem::Check(e) = &cs[i] {
            let ghost p = rexprs(out@);
            out.push(e);
            assert(rexprs(out@) =~= p.push(ev(*e)));
            assert(rexprs(out@) =~= o + item_checks(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
}

fn push_def<'a>(out: &mut Vec<&'a PExpr>, c: &'a ColDef)
    ensures
        rexprs(final(out)@) == rexprs(old(out)@) + def_checks(c@),
{
    let ghost o = rexprs(out@);
    push_items(out, &c.cons);
    if let Some(d) = &c.def {
        push_items(out, &d.cons);
    }
    assert(rexprs(out@) =~= o + def_checks(c@));
}

/// The column comes with a CHECK.
pub fn has_check(c: &ColDef) -> (r: bool)
    ensures
        r == (def_checks(c@).len() > 0),
{
    let mut out: Vec<&PExpr> = Vec::new();
    push_def(&mut out, c);
    assert(rexprs(out@).len() == def_checks(c@).len());
    out.len() > 0
}

fn checks_of<'a>(cols: &'a Vec<ColDef>, cons: &'a Vec<TabCon>) -> (r: Vec<&'a PExpr>)
    ensures
        rexprs(r@) == col_checks(defsv(cols@)) + tab_checks(consv(cons@)),
{
    let ghost d = defsv(cols@);
    let mut out: Vec<&PExpr> = Vec::new();
    let mut i = 0;
    assert(rexprs(out@) =~= col_checks(d.take(0)));
    while i < cols.len()
        invariant
            i <= cols@.len(),
            d == defsv(cols@),
            rexprs(out@) == col_checks(d.take(i as int)),
        decreases cols@.len() - i,
    {
        assert(d.take(i + 1).drop_last() =~= d.take(i as int));
        assert(d.take(i + 1).last() == cols@[i as int]@);
        push_def(&mut out, &cols[i]);
        i += 1;
    }
    assert(d.take(i as int) =~= d);
    let ghost w = consv(cons@);
    let ghost a = rexprs(out@);
    let mut i = 0;
    assert(a + tab_checks(w.take(0)) =~= a);
    while i < cons.len()
        invariant
            i <= cons@.len(),
            w == consv(cons@),
            rexprs(out@) == a + tab_checks(w.take(i as int)),
        decreases cons@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == cons@[i as int]@);
        if let TabCon::Check(e) = &cons[i] {
            let ghost p = rexprs(out@);
            out.push(e);
            assert(rexprs(out@) =~= p.push(ev(*e)));
            assert(rexprs(out@) =~= a + tab_checks(w.take(i + 1)));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

proof fn lemma_add_checks_err(sc: SSchema, es: Seq<SExpr>, i: int)
    requires
        0 <= i <= es.len(),
        add_checks(sc, es.take(i)) is Err,
    ensures
        add_checks(sc, es) == add_checks(sc, es.take(i)),
    decreases es.len(),
{
    if i == es.len() {
        assert(es.take(i) =~= es);
    } else {
        assert(es.drop_last().take(i) =~= es.take(i));
        lemma_add_checks_err(sc, es.drop_last(), i);
    }
}

/// `sem::add_checks` of the constraints of a table
pub fn add_checks_exec(sc: Schema, cols: &Vec<ColDef>, cons: &Vec<TabCon>) -> (r: Result<Schema, SqlErr>)
    ensures
        match r {
            Ok(s) => add_checks(sc@, col_checks(defsv(cols@)) + tab_checks(consv(cons@))) == Ok::<SSchema, SqlErr>(s@),
            Err(e) => add_checks(sc@, col_checks(defsv(cols@)) + tab_checks(consv(cons@))) == Err::<SSchema, SqlErr>(e),
        },
{
    hide(make_check);
    let es = checks_of(cols, cons);
    let ghost w = rexprs(es@);
    let ghost s0 = sc@;
    let mut s = sc;
    let mut i = 0;
    while i < es.len()
        invariant
            i <= es@.len(),
            w == rexprs(es@),
            w == col_checks(defsv(cols@)) + tab_checks(consv(cons@)),
            s0 == sc@,
            s@.cols == s0.cols,
            add_checks(s0, w.take(i as int)) == Ok::<SSchema, SqlErr>(s@),
        decreases es@.len() - i,
    {
        let ghost t = w.take(i + 1);
        assert(t.drop_last() =~= w.take(i as int));
        assert(t.last() == ev(*es@[i as int]));
        let ghost b = s@;
        match make_check_exec(&s.cols, es[i]) {
            Err(e) => {
                proof {
                    assert(add_checks(s0, t) == Err::<SSchema, SqlErr>(e));
                    lemma_add_checks_err(s0, w, i + 1);
                }
                return Err(e);
            },
            Ok(c) => {
                s.checks.push(c);
                assert(s@.checks =~= b.checks.push(rv(c)));
            },
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(s)
}

proof fn lemma_check_all_err(cs: Seq<SRExpr>, r: SRow, i: int)
    requires
        0 <= i <= cs.len(),
        check_all(cs.take(i), r) is Err,
    ensures
        check_all(cs, r) == check_all(cs.take(i), r),
    decreases cs.len(),
{
    reveal(check_all);
    if i == cs.len() {
        assert(cs.take(i) =~= cs);
    } else {
        assert(cs.drop_last().take(i) =~= cs.take(i));
        lemma_check_all_err(cs.drop_last(), r, i);
    }
}

/// `sem::check_all`
pub fn check_all_exec(cs: &Vec<CExpr>, r: &Row) -> (x: Result<(), SqlErr>)
    ensures
        x == check_all(cexprs(cs@), vals(r@)),
{
    hide(eval);
    reveal(check_all);
    let ghost w = cexprs(cs@);
    let mut i = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            w == cexprs(cs@),
            check_all(w.take(i as int), vals(r@)) == Ok::<(), SqlErr>(()),
        decreases cs@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == rv(cs@[i as int]));
        reveal(check_all);
        let bad = match eval_exec(&cs[i], r) {
            Ok(Val::Bool(false)) => Some(SqlErr::Check),
            Ok(_) => None,
            Err(e) => Some(e),
        };
        if let Some(e) = bad {
            proof {
                lemma_check_all_err(w, vals(r@), i + 1);
            }
            return Err(e);
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(())
}

fn reads_col_exec(e: &CExpr, p: usize) -> (r: bool)
    ensures
        r == reads_col(rv(*e), p as int),
    decreases e,
{
    match e {
        RExpr::Lit(_) => false,
        RExpr::Col(i) => *i == p,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => reads_col_exec(x, p),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => reads_col_exec(a, p) || reads_col_exec(b, p),
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => reads_col_exec(c, p) || reads_col_exec(a, p) || reads_col_exec(b, p),
    }
}

fn less_expr_exec(e: &CExpr, p: usize) -> (r: CExpr)
    ensures
        rv(r) == less_expr(rv(*e), p as int),
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v.copy()),
        RExpr::Col(i) => RExpr::Col(
            if *i > p {
                *i - 1
            } else {
                *i
            },
        ),
        RExpr::Not(x) => RExpr::Not(Box::new(less_expr_exec(x, p))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(less_expr_exec(x, p))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(less_expr_exec(x, p))),
        RExpr::Bin(o, a, b) => RExpr::Bin(*o, Box::new(less_expr_exec(a, p)), Box::new(less_expr_exec(b, p))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(less_expr_exec(c, p)), Box::new(less_expr_exec(a, p)), Box::new(less_expr_exec(b, p))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(*f, Box::new(less_expr_exec(c, p)), Box::new(less_expr_exec(a, p)), Box::new(less_expr_exec(b, p))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(less_expr_exec(a, p)), Box::new(less_expr_exec(b, p))),
        RExpr::Fun(f, x) => RExpr::Fun(*f, Box::new(less_expr_exec(x, p))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(less_expr_exec(x, p)), *vs),
    }
}

pub fn less_checks_exec(cs: &Vec<CExpr>, p: usize) -> (r: Vec<CExpr>)
    ensures
        cexprs(r@) == less_checks(cexprs(cs@), p as int),
{
    let ghost w = cexprs(cs@);
    let mut out: Vec<CExpr> = Vec::new();
    let mut i = 0;
    assert(cexprs(out@) =~= less_checks(w.take(0), p as int));
    while i < cs.len()
        invariant
            i <= cs@.len(),
            w == cexprs(cs@),
            cexprs(out@) == less_checks(w.take(i as int), p as int),
        decreases cs@.len() - i,
    {
        let ghost o = out@;
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == rv(cs@[i as int]));
        if !reads_col_exec(&cs[i], p) {
            out.push(less_expr_exec(&cs[i], p));
            assert(cexprs(out@) =~= cexprs(o).push(rv(out@.last())));
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    out
}

// ---- in the schema's row ----

fn op_code_exec(o: BinOp) -> (r: i64)
    ensures
        r == op_code(o),
{
    match o {
        BinOp::Or => 0,
        BinOp::And => 1,
        BinOp::Eq => 2,
        BinOp::Ne => 3,
        BinOp::Lt => 4,
        BinOp::Le => 5,
        BinOp::Gt => 6,
        BinOp::Ge => 7,
        BinOp::Like => 8,
        BinOp::Add => 9,
        BinOp::Sub => 10,
        BinOp::Mul => 11,
        BinOp::Div => 12,
        BinOp::Rem => 13,
        BinOp::Comma => 14,
        BinOp::Then => 15,
        BinOp::When => 16,
        BinOp::Else => 17,
        BinOp::Cat => 18,
        BinOp::As => 19,
    }
}

fn fun_at(n: i64, Ghost(f): Ghost<Fun>) -> (r: Fun)
    requires
        n == fun_code(f),
    ensures
        r == f,
{
    match n {
        0 => Fun::Abs,
        1 => Fun::Length,
        2 => Fun::Lower,
        3 => Fun::Upper,
        4 => Fun::Trim,
        5 => Fun::Ltrim,
        6 => Fun::Rtrim,
        7 => Fun::ToText,
        8 => Fun::ToInt,
        _ => Fun::ToBool,
    }
}

fn fun3_at(n: i64, Ghost(f): Ghost<Fun3>) -> (r: Fun3)
    requires
        n == fun3_code(f),
    ensures
        r == f,
{
    match n {
        0 => Fun3::Substr,
        1 => Fun3::Replace,
        _ => Fun3::NullIf,
    }
}

/// The operator with the code `n`.
fn op_at(n: i64, Ghost(o): Ghost<BinOp>) -> (r: BinOp)
    requires
        n == op_code(o),
    ensures
        r == o,
{
    match n {
        0 => BinOp::Or,
        1 => BinOp::And,
        2 => BinOp::Eq,
        3 => BinOp::Ne,
        4 => BinOp::Lt,
        5 => BinOp::Le,
        6 => BinOp::Gt,
        7 => BinOp::Ge,
        8 => BinOp::Like,
        9 => BinOp::Add,
        10 => BinOp::Sub,
        11 => BinOp::Mul,
        12 => BinOp::Div,
        13 => BinOp::Rem,
        14 => BinOp::Comma,
        15 => BinOp::Then,
        16 => BinOp::When,
        17 => BinOp::Else,
        18 => BinOp::Cat,
        _ => BinOp::As,
    }
}

pub fn push_val_of(v: &mut Vec<Value>, x: Value)
    ensures
        vals(final(v)@) == vals(old(v)@) + seq![x@],
{
    let ghost o = vals(v@);
    v.push(x);
    assert(vals(v@) =~= o + seq![x@]);
}

/// Appends the row of `e`.
#[verifier::spinoff_prover]
fn push_expr(v: &mut Vec<Value>, e: &CExpr)
    requires
        check_wf(rv(*e), MAX_COLS as nat),
    ensures
        vals(final(v)@) == vals(old(v)@) + expr_row(rv(*e)),
    decreases e,
{
    let ghost o = vals(v@);
    let code: i64 = match e {
        RExpr::Lit(_) => 0,
        RExpr::Col(_) => 1,
        RExpr::Not(_) => 2,
        RExpr::Neg(_) => 3,
        RExpr::IsNull(_) => 4,
        RExpr::If(_, _, _) => 5,
        RExpr::Coalesce(_, _) => 6,
        RExpr::Among(_, _) => 7,
        RExpr::Fun(f, _) => match f {
            Fun::Abs => 10,
            Fun::Length => 11,
            Fun::Lower => 12,
            Fun::Upper => 13,
            Fun::Trim => 14,
            Fun::Ltrim => 15,
            Fun::Rtrim => 16,
            Fun::ToText => 17,
            Fun::ToInt => 18,
            Fun::ToBool => 19,
        },
        RExpr::Fun3(f, _, _, _) => match f {
            Fun3::Substr => 50,
            Fun3::Replace => 51,
            Fun3::NullIf => 52,
        },
        RExpr::Bin(op, _, _) => 20 + op_code_exec(*op),
    };
    push_val_of(v, Val::Int(code));
    match e {
        RExpr::Lit(x) => push_val_of(v, x.copy()),
        RExpr::Col(i) => push_val_of(v, Val::Int(*i as i64)),
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => push_expr(v, x),
        RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => {
            push_expr(v, a);
            push_expr(v, b);
        },
        RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => {
            push_expr(v, c);
            push_expr(v, a);
            push_expr(v, b);
        },
    }
    assert(vals(v@) =~= o + expr_row(rv(*e)));
}

pub fn push_checks(v: &mut Vec<Value>, cs: &Vec<CExpr>, Ghost(n): Ghost<nat>)
    requires
        n <= MAX_COLS,
        forall|i: int| 0 <= i < cs@.len() ==> check_wf(#[trigger] cexprs(cs@)[i], n),
    ensures
        vals(final(v)@) == vals(old(v)@) + checks_row(cexprs(cs@)),
{
    hide(expr_row);
    let ghost o = vals(v@);
    let ghost w = cexprs(cs@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < cs.len()
        invariant
            i <= cs@.len(),
            n <= MAX_COLS,
            w == cexprs(cs@),
            forall|i: int| 0 <= i < w.len() ==> check_wf(#[trigger] w[i], n),
            vals(v@) + checks_row(w.skip(i as int)) == o + checks_row(w),
        decreases cs@.len() - i,
    {
        let ghost p = vals(v@);
        let ghost s = w.skip(i as int);
        proof {
            assert(s[0] == rv(cs@[i as int]));
            assert(check_wf(w[i as int], n));
            lemma_below_up(w[i as int], n as int, MAX_COLS as int);
            assert(s.skip(1) =~= w.skip(i + 1));
        }
        push_val_of(v, Val::Bool(true));
        push_expr(v, &cs[i]);
        assert(vals(v@) + checks_row(w.skip(i + 1)) =~= p + checks_row(s));
        i += 1;
    }
    assert(vals(v@) + checks_row(w.skip(i as int)) =~= vals(v@));
}

proof fn lemma_below_up(e: SRExpr, n: int, m: int)
    requires
        cols_below(e, n),
        n <= m,
    ensures
        cols_below(e, m),
    decreases m - n,
{
    if n < m {
        lemma_below_more(e, n);
        lemma_below_up(e, n + 1, m);
    }
}

pub proof fn lemma_wf_up(e: SRExpr, n: nat, m: nat)
    requires
        check_wf(e, n),
        n <= m,
    ensures
        check_wf(e, m),
{
    lemma_below_up(e, n as int, m as int);
}

pub proof fn lemma_checks_first(s: Seq<SRExpr>)
    ensures
        s.len() == 0 ==> checks_row(s).len() == 0,
        s.len() > 0 ==> checks_row(s).len() > 0 && checks_row(s)[0] == Val::<Seq<u8>>::Bool(true) && checks_row(s).skip(1) == expr_row(s[0])
            + checks_row(s.skip(1)),
{
    if s.len() > 0 {
        assert(checks_row(s).skip(1) =~= expr_row(s[0]) + checks_row(s.skip(1)));
    }
}

/// The number at `p`.
pub fn int_at(v: &Vec<Value>, p: usize, Ghost(n): Ghost<i64>, Ghost(z): Ghost<SRow>) -> (r: i64)
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == seq![Val::<Seq<u8>>::Int(n)] + z,
    ensures
        r == n,
        p < v@.len(),
        vals(v@).skip(p + 1) == z,
{
    let ghost s = vals(v@).skip(p as int);
    assert(s.len() > 0 && s[0] == Val::<Seq<u8>>::Int(n));
    assert(s[0] == v@[p as int]@);
    assert(vals(v@).skip(p + 1) =~= s.skip(1));
    assert(s.skip(1) =~= z);
    match &v[p] {
        Val::Int(i) => *i,
        _ => 0,
    }
}

/// The first number says which form it is.
proof fn lemma_code(e: SRExpr)
    ensures
        ({
            let n = expr_code(e);
            &&& 0 <= n < 60
            &&& n == 0 <==> e is Lit
            &&& n == 1 <==> e is Col
            &&& n == 2 <==> e is Not
            &&& n == 3 <==> e is Neg
            &&& n == 4 <==> e is IsNull
            &&& n == 5 <==> e is If
            &&& n == 6 <==> e is Coalesce
            &&& n == 7 <==> e is Among
            &&& 10 <= n < 20 <==> e is Fun
            &&& 20 <= n < 50 <==> e is Bin
            &&& 50 <= n <==> e is Fun3
            &&& e matches RExpr::Fun(f, _) ==> n - 10 == fun_code(f)
            &&& e matches RExpr::Fun3(f, _, _, _) ==> n - 50 == fun3_code(f)
            &&& e matches RExpr::Bin(o, _, _) ==> n - 20 == op_code(o)
        }),
{
}

/// Reads the expression `e` at `p`: it and where it ends.
#[verifier::spinoff_prover]
fn read_expr(v: &Vec<Value>, p: usize, Ghost(e): Ghost<SRExpr>, Ghost(z): Ghost<SRow>) -> (r: (CExpr, usize))
    requires
        p <= v@.len(),
        check_wf(e, MAX_COLS as nat),
        vals(v@).skip(p as int) == expr_row(e) + z,
    ensures
        rv(r.0) == e,
        r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
    decreases e,
{
    hide(expr_code);
    proof {
        lemma_code(e);
    }
    let ghost w = vals(v@);
    let ghost body = expr_row(e).skip(1);
    assert(expr_row(e) + z =~= seq![Val::Int(expr_code(e) as i64)] + (body + z));
    let len = v.len();
    let n = int_at(v, p, Ghost(expr_code(e) as i64), Ghost(body + z));
    let q = p + 1;
    if n == 0 {
        assert(body =~= seq![e->Lit_0]);
        assert(w.skip(q as int)[0] == e->Lit_0);
        assert(w.skip(q as int).skip(1) =~= z);
        assert(w.skip(q + 1) =~= w.skip(q as int).skip(1));
        return (RExpr::Lit(v[q].copy()), q + 1);
    }
    if n == 1 {
        assert(body =~= seq![Val::Int(e->Col_0 as i64)]);
        let i = int_at(v, q, Ghost(e->Col_0 as i64), Ghost(z));
        return (RExpr::Col(i as usize), q + 1);
    }
    if n == 5 || n >= 50 {
        let ghost (c, a, b) = match e {
            RExpr::If(c, a, b) | RExpr::Fun3(_, c, a, b) => (*c, *a, *b),
            _ => arbitrary(),
        };
        assert(body =~= expr_row(c) + (expr_row(a) + expr_row(b)));
        assert(body + z =~= expr_row(c) + (expr_row(a) + (expr_row(b) + z)));
        let (c, q) = read_expr(v, q, Ghost(c), Ghost(expr_row(a) + (expr_row(b) + z)));
        let (a, q) = read_expr(v, q, Ghost(a), Ghost(expr_row(b) + z));
        let (b, q) = read_expr(v, q, Ghost(b), Ghost(z));
        let (c, a, b) = (Box::new(c), Box::new(a), Box::new(b));
        return (match n {
            5 => RExpr::If(c, a, b),
            _ => RExpr::Fun3(fun3_at(n - 50, Ghost(e->Fun3_0)), c, a, b),
        }, q);
    }
    if n == 6 || n >= 20 {
        let ghost (a, b) = match e {
            RExpr::Bin(_, a, b) | RExpr::Coalesce(a, b) => (*a, *b),
            _ => arbitrary(),
        };
        assert(body =~= expr_row(a) + expr_row(b));
        assert(body + z =~= expr_row(a) + (expr_row(b) + z));
        let (a, q) = read_expr(v, q, Ghost(a), Ghost(expr_row(b) + z));
        let (b, q) = read_expr(v, q, Ghost(b), Ghost(z));
        if n == 6 {
            return (RExpr::Coalesce(Box::new(a), Box::new(b)), q);
        }
        return (RExpr::Bin(op_at(n - 20, Ghost(e->Bin_0)), Box::new(a), Box::new(b)), q);
    }
    let ghost x = match e {
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) => *x,
        _ => arbitrary(),
    };
    assert(body =~= expr_row(x));
    let (x, q) = read_expr(v, q, Ghost(x), Ghost(z));
    let x = Box::new(x);
    let r = match n {
        2 => RExpr::Not(x),
        3 => RExpr::Neg(x),
        4 => RExpr::IsNull(x),
        _ => RExpr::Fun(fun_at(n - 10, Ghost(e->Fun_0)), x),
    };
    (r, q)
}

/// The CHECKs, from the value `p` on.
pub fn decode_checks(v: &Vec<Value>, p: usize, Ghost(cs): Ghost<Seq<SRExpr>>, Ghost(n): Ghost<nat>, Ghost(z): Ghost<SRow>) -> (r: (Vec<CExpr>, usize))
    requires
        p <= v@.len(),
        vals(v@).skip(p as int) == checks_row(cs) + z,
        z.len() > 0 ==> z[0] != Val::<Seq<u8>>::Bool(true),
        n <= MAX_COLS,
        forall|i: int| 0 <= i < cs.len() ==> check_wf(#[trigger] cs[i], n),
    ensures
        cexprs(r.0@) == cs,
        r.1 <= v@.len(),
        vals(v@).skip(r.1 as int) == z,
{
    hide(expr_row);
    hide(checks_row);
    let ghost w = vals(v@);
    let mut out: Vec<CExpr> = Vec::new();
    let mut p = p;
    assert(cs.skip(0) =~= cs);
    while p < v.len() && matches!(&v[p], Val::Bool(true))
        invariant
            p <= v@.len(),
            w == vals(v@),
            z.len() > 0 ==> z[0] != Val::<Seq<u8>>::Bool(true),
            n <= MAX_COLS,
            forall|i: int| 0 <= i < cs.len() ==> check_wf(#[trigger] cs[i], n),
            out@.len() <= cs.len(),
            forall|i: int| 0 <= i < out@.len() ==> rv(#[trigger] out@[i]) == cs[i],
            w.skip(p as int) == checks_row(cs.skip(out@.len() as int)) + z,
        decreases v@.len() - p,
    {
        let ghost s = cs.skip(out@.len() as int);
        let ghost e = cs[out@.len() as int];
        proof {
            lemma_checks_first(s);
            assert(w.skip(p as int)[0] == w[p as int]);
            assert(s.len() == 0 ==> w.skip(p as int) =~= z);
            assert(s.len() > 0);
            assert(s[0] == e);
            assert(w.skip(p as int).skip(1) =~= checks_row(s).skip(1) + z);
            lemma_assoc(expr_row(e), checks_row(s.skip(1)), z);
            assert(s.skip(1) =~= cs.skip(out@.len() + 1int));
            assert(w.skip(p + 1) =~= w.skip(p as int).skip(1));
            assert(check_wf(e, n));
            lemma_below_up(e, n as int, MAX_COLS as int);
        }
        let ghost at = p;
        let (x, q) = read_expr(v, p + 1, Ghost(e), Ghost(checks_row(s.skip(1)) + z));
        proof {
            // it has moved on
            assert(w.skip(q as int).len() == w.len() - q);
            assert(w.skip(at + 1).len() == expr_row(e).len() + (checks_row(s.skip(1)).len() + z.len()));
        }
        out.push(x);
        p = q;
    }
    proof {
        let s = cs.skip(out@.len() as int);
        lemma_checks_first(s);
        if s.len() > 0 {
            assert(w.skip(p as int)[0] == checks_row(s)[0]);
            assert(w.skip(p as int)[0] == w[p as int]);
        }
        assert(checks_row(s) + z =~= z);
        assert(cexprs(out@) =~= cs);
    }
    (out, p)
}

} // verus!
