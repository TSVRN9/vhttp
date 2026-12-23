//! Name resolution and type checking, proved equal to `sem::bind_*`.
use crate::ast::*;
use crate::dml::copy_expr;
use crate::eval::*;
use crate::lex::same;
use crate::plan::cols_below_exec;
use crate::schema::*;
use crate::sem::*;
use crate::val::*;
use crate::values::*;
use vstd::prelude::*;

verus! {

pub struct Agg<'a> {
    pub f: AggFn,
    pub arg: XExpr<'a>,
}

pub open spec fn aggsv(s: Seq<Agg>) -> Seq<SAgg> {
    s.map_values(|a: Agg| SAgg { f: a.f, arg: rv(a.arg) })
}

/// `sem::Cx`.
#[derive(Clone, Copy)]
pub struct Env<'s, 'a> {
    pub scope: &'s Vec<ScopeCol>,
    pub args: Args<'a>,
    pub group: Option<&'s Vec<usize>>,
    pub cols: Option<&'s Vec<Hidden>>,
}

impl<'s, 'a> View for Env<'s, 'a> {
    type V = Cx;

    open spec fn view(&self) -> Cx {
        Cx {
            scope: scopev(self.scope@),
            args: self.args@,
            group: match self.group {
                Some(g) => Some(g@),
                None => None,
            },
            cols: match self.cols {
                Some(c) => c@,
                None => Seq::empty(),
            },
        }
    }
}

/// An expression with its type; the aggregates are kept apart, in a list that grows.
pub type Typed<'a> = (XExpr<'a>, OTy);

pub open spec fn boundv(r: Result<Typed, SqlErr>, aggs: Seq<Agg>) -> Res<Bound> {
    match r {
        Ok(t) => Ok(Bound { e: rv(t.0), ty: t.1, aggs: aggsv(aggs) }),
        Err(e) => Err(e),
    }
}

pub fn fits_exec(t: OTy, want: Ty) -> (r: bool)
    ensures
        r == fits(t, want),
{
    match t {
        None => true,
        Some(x) => x == want,
    }
}

fn bin_ty_exec(o: BinOp, a: OTy, b: OTy) -> (r: Result<Ty, SqlErr>)
    ensures
        r == bin_ty(o, a, b),
{
    if matches!(o, BinOp::And | BinOp::Or) {
        if fits_exec(a, Ty::Bool) && fits_exec(b, Ty::Bool) {
            Ok(Ty::Bool)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if is_arith_exec(o) {
        if fits_exec(a, Ty::Int) && fits_exec(b, Ty::Int) {
            Ok(Ty::Int)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if matches!(o, BinOp::Like) {
        if fits_exec(a, Ty::Text) && fits_exec(b, Ty::Text) {
            Ok(Ty::Bool)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if matches!(o, BinOp::Cat) {
        if fits_exec(a, Ty::Text) && fits_exec(b, Ty::Text) {
            Ok(Ty::Text)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if matches!(o, BinOp::Comma | BinOp::As | BinOp::Then | BinOp::When | BinOp::Else) {
        Err(SqlErr::Syntax)
    } else {
        match (a, b) {
            (Some(x), Some(y)) => if x == y {
                Ok(Ty::Bool)
            } else {
                Err(SqlErr::WrongType)
            },
            _ => Ok(Ty::Bool),
        }
    }
}

fn agg_ty_exec(f: AggFn, arg: OTy) -> (r: Result<OTy, SqlErr>)
    ensures
        r == agg_ty(f, arg),
{
    match f {
        AggFn::Count | AggFn::CountDistinct => Ok(Some(Ty::Int)),
        AggFn::Sum | AggFn::SumDistinct | AggFn::Avg | AggFn::AvgDistinct => if fits_exec(arg, Ty::Int) {
            Ok(Some(Ty::Int))
        } else {
            Err(SqlErr::WrongType)
        },
        _ => Ok(arg),
    }
}

fn b_agg_exec<'a>(cx: &Env<'_, 'a>, f: AggFn, arg: XExpr<'a>, ty: OTy, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == b_agg(cx@, f, rv(arg), ty, aggsv(old(aggs)@)),
{
    match cx.group {
        None => Err(SqlErr::Aggregate),
        Some(g) => {
            if g.len() >= MAX_COLS || aggs.len() >= MAX_COLS - g.len() {
                return Err(SqlErr::TooMany);
            }
            let i = g.len() + aggs.len();
            let ghost prev = aggs@;
            aggs.push(Agg { f, arg });
            assert(aggsv(aggs@) =~= aggsv(prev).push(SAgg { f, arg: rv(arg) }));
            let e: XExpr = RExpr::Col(i);
            Ok((e, ty))
        },
    }
}

fn b_lit_exec<'a>(v: Value, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_lit(v@, aggsv(aggs)),
{
    let t = ty_of_exec(&v);
    Ok((RExpr::Lit(v), t))
}

fn b_sub_exec<'a>(u: Use, k: u64, cx: &Env<'_, 'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_sub(u, k, cx@, aggsv(aggs)),
{
    if k >= cx.args.subs.len() as u64 {
        return Err(SqlErr::Syntax);
    }
    let k = k as usize;
    let s = &cx.args.subs[k];
    assert(cx@.args.subs[k as int] == s@);
    match s {
        Sub::Known { width, ty, vals } => match u {
            Use::Exists => b_lit_exec(Val::Bool(vals.len() > 0), Ghost(aggs)),
            Use::Value => if *width != 1 || vals.len() > 1 {
                Err(SqlErr::WrongCount)
            } else {
                let v = if vals.len() == 0 {
                    Val::Null
                } else {
                    vals.at(0).copy()
                };
                Ok((RExpr::Lit(v), *ty))
            },
            Use::List => Err(SqlErr::Syntax),
        },
        Sub::Each { .. } => {
            let at = match cx.cols {
                None => return Err(SqlErr::NoSuchColumn),
                Some(c) => if k >= c.len() {
                    return Err(SqlErr::NoSuchColumn);
                } else {
                    c[k]
                },
            };
            match at {
                None => Err(SqlErr::NoSuchColumn),
                Some((at, ty)) => if cx.group.is_some() {
                    Err(SqlErr::NotGrouped)
                } else {
                    Ok((RExpr::Col(at), ty))
                },
            }
        },
    }
}

fn b_among_exec<'a>(x: Typed<'a>, k: u64, args: Args<'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_among(Bound { e: rv(x.0), ty: x.1, aggs: aggsv(aggs) }, k, args@),
{
    if k >= args.subs.len() as u64 {
        return Err(SqlErr::Syntax);
    }
    let s = &args.subs[k as usize];
    assert(args@.subs[k as int] == s@);
    match s {
        Sub::Known { width, ty, vals } => if *width != 1 {
            Err(SqlErr::WrongCount)
        } else if !same_ty_exec(x.1, *ty) {
            Err(SqlErr::WrongType)
        } else {
            Ok((RExpr::Among(Box::new(x.0), vals), Some(Ty::Bool)))
        },
        Sub::Each { .. } => Err(SqlErr::NoSuchColumn),
    }
}

/// `sem::outer_col`
fn outer_col_exec(o: Option<&Outer>, q: Option<&Vec<u8>>, n: &Vec<u8>) -> (r: Result<(Value, Ty), SqlErr>)
    ensures
        match r {
            Ok((v, ty)) => outer_col(outerv(o), orefv(q), n@) == Ok::<(SVal, Ty), SqlErr>((v@, ty)),
            Err(e) => outer_col(outerv(o), orefv(q), n@) == Err::<(SVal, Ty), SqlErr>(e),
        },
    decreases o,
{
    let l = match o {
        None => return Err(SqlErr::NoSuchColumn),
        Some(l) => l,
    };
    assert(outerv(o).drop_last() =~= outerv(l.up));
    match resolve_exec(l.scope, q, n) {
        Ok(i) => {
            let v = if i < l.row.len() {
                l.row[i].copy()
            } else {
                Val::Null
            };
            assert(scopev(l.scope@)[i as int] == l.scope@[i as int]@);
            Ok((v, l.scope[i].ty))
        },
        Err(SqlErr::NoSuchColumn) => outer_col_exec(l.up, q, n),
        Err(e) => Err(e),
    }
}

fn bind_col<'a>(q: &Option<Vec<u8>>, c: &Vec<u8>, cx: &Env<'_, 'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == bind(Expr::Col(oname(*q), c@), cx@, aggsv(aggs)),
{
    match resolve_exec(cx.scope, q.as_ref(), c) {
        Err(SqlErr::NoSuchColumn) => match outer_col_exec(cx.args.outer, q.as_ref(), c) {
            Err(e) => Err(e),
            Ok((v, ty)) => Ok((RExpr::Lit(v), Some(ty))),
        },
        Err(e) => Err(e),
        Ok(i) => {
            let ty = cx.scope[i].ty;
            assert(cx@.scope[i as int] == cx.scope@[i as int]@);
            match cx.group {
                None => Ok((RExpr::Col(i), Some(ty))),
                Some(g) => {
                    let p = pos_of_exec(g, i);
                    if p < g.len() {
                        Ok((RExpr::Col(p), Some(ty)))
                    } else {
                        Err(SqlErr::NotGrouped)
                    }
                },
            }
        },
    }
}

fn same_ty_exec(a: OTy, b: OTy) -> (r: bool)
    ensures
        r == same_ty(a, b),
{
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        _ => true,
    }
}

/// What `t` stands for next to the aggregates `aggs`.
pub open spec fn tb(t: Typed, aggs: Seq<Agg>) -> Bound {
    Bound { e: rv(t.0), ty: t.1, aggs: aggsv(aggs) }
}

fn b_bin_exec<'a>(o: BinOp, a: Typed<'a>, b: Typed<'a>, Ghost(x): Ghost<Seq<Agg>>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_bin(o, tb(a, x), tb(b, aggs)),
{
    match bin_ty_exec(o, a.1, b.1) {
        Err(e) => Err(e),
        Ok(t) => Ok((RExpr::Bin(o, Box::new(a.0), Box::new(b.0)), Some(t))),
    }
}

fn b_not_exec<'a>(not: bool, e: XExpr<'a>) -> (r: XExpr<'a>)
    ensures
        rv(r) == b_not(not, rv(e)),
{
    if not {
        RExpr::Not(Box::new(e))
    } else {
        e
    }
}

fn repeats_exec(e: &PExpr) -> (r: bool)
    ensures
        r == repeats(ev(*e)),
    decreases e,
{
    match e {
        Expr::In(_, _, _) | Expr::Between(_, _, _, _) => true,
        Expr::Case(b, x) => *b || repeats_exec(x),
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Call(_, x) => repeats_exec(x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) => repeats_exec(l) || repeats_exec(r),
        _ => false,
    }
}

fn fun_of_exec(f: &Vec<u8>) -> (r: Option<Fun>)
    ensures
        r == fun_of(f@),
{
    if same(f.as_slice(), b"abs") {
        Some(Fun::Abs)
    } else if same(f.as_slice(), b"length") {
        Some(Fun::Length)
    } else if same(f.as_slice(), b"lower") {
        Some(Fun::Lower)
    } else if same(f.as_slice(), b"upper") {
        Some(Fun::Upper)
    } else if same(f.as_slice(), b"trim") {
        Some(Fun::Trim)
    } else if same(f.as_slice(), b"ltrim") {
        Some(Fun::Ltrim)
    } else if same(f.as_slice(), b"rtrim") {
        Some(Fun::Rtrim)
    } else {
        None
    }
}

fn b_fun_exec<'a>(f: Fun, b: Typed<'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_fun(f, tb(b, aggs)),
{
    let (from, to) = match f {
        Fun::Abs => (Ty::Int, Ty::Int),
        Fun::Length => (Ty::Text, Ty::Int),
        _ => (Ty::Text, Ty::Text),
    };
    if fits_exec(b.1, from) {
        Ok((RExpr::Fun(f, Box::new(b.0)), Some(to)))
    } else {
        Err(SqlErr::WrongType)
    }
}

fn fun3_of_exec(f: &Vec<u8>) -> (r: Option<Fun3>)
    ensures
        r == fun3_of(f@),
{
    if same(f.as_slice(), b"substr") || same(f.as_slice(), b"substring") {
        Some(Fun3::Substr)
    } else if same(f.as_slice(), b"replace") {
        Some(Fun3::Replace)
    } else if same(f.as_slice(), b"nullif") {
        Some(Fun3::NullIf)
    } else {
        None
    }
}

fn b_cast_exec<'a>(b: Typed<'a>, ty: Ty, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Typed<'a>)
    ensures
        tb(r, aggs) == b_cast(tb(b, aggs), ty),
{
    let f = match ty {
        Ty::Text => Fun::ToText,
        Ty::Int => Fun::ToInt,
        Ty::Bool => Fun::ToBool,
    };
    (RExpr::Fun(f, Box::new(b.0)), Some(ty))
}

fn b_fun3_exec<'a>(f: Fun3, a: Typed<'a>, b: Typed<'a>, c: Typed<'a>, Ghost(x): Ghost<Seq<Agg>>, Ghost(y): Ghost<Seq<Agg>>, Ghost(aggs): Ghost<
    Seq<Agg>,
>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_fun3(f, tb(a, x), tb(b, y), tb(c, aggs)),
{
    let ty = match f {
        Fun3::Substr => {
            if !fits_exec(a.1, Ty::Text) || !fits_exec(b.1, Ty::Int) || !fits_exec(c.1, Ty::Int) {
                return Err(SqlErr::WrongType);
            }
            Some(Ty::Text)
        },
        Fun3::Replace => {
            if !fits_exec(a.1, Ty::Text) || !fits_exec(b.1, Ty::Text) || !fits_exec(c.1, Ty::Text) {
                return Err(SqlErr::WrongType);
            }
            Some(Ty::Text)
        },
        Fun3::NullIf => {
            if !same_ty_exec(a.1, b.1) {
                return Err(SqlErr::WrongType);
            }
            if a.1.is_none() {
                b.1
            } else {
                a.1
            }
        },
    };
    Ok((RExpr::Fun3(f, Box::new(a.0), Box::new(b.0), Box::new(c.0)), ty))
}

fn b_coalesce_exec<'a>(a: Typed<'a>, b: Typed<'a>, Ghost(x): Ghost<Seq<Agg>>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_coalesce(tb(a, x), tb(b, aggs)),
{
    if same_ty_exec(a.1, b.1) {
        Ok((RExpr::Coalesce(Box::new(a.0), Box::new(b.0)), if a.1.is_none() { b.1 } else { a.1 }))
    } else {
        Err(SqlErr::WrongType)
    }
}

pub open spec fn otv(x: Option<&Typed>) -> Option<(SRExpr, OTy)> {
    match x {
        Some(t) => Some((rv(t.0), t.1)),
        None => None,
    }
}

fn b_when_exec<'a>(x: Option<&Typed<'a>>, c: Typed<'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_when(otv(x), tb(c, aggs)),
{
    match x {
        Some(t) => b_bin_exec(BinOp::Eq, (copy_expr(&t.0), t.1), c, Ghost(aggs), Ghost(aggs)),
        None => if fits_exec(c.1, Ty::Bool) {
            Ok(c)
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

fn b_if_exec<'a>(c: XExpr<'a>, v: Typed<'a>, els: Typed<'a>, Ghost(x): Ghost<Seq<Agg>>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, aggs) == b_if(rv(c), tb(v, aggs), tb(els, x)),
{
    if same_ty_exec(v.1, els.1) {
        Ok((RExpr::If(Box::new(c), Box::new(v.0), Box::new(els.0)), if v.1.is_none() { els.1 } else { v.1 }))
    } else {
        Err(SqlErr::WrongType)
    }
}

fn bind_in_exec<'a>(x: &Typed<'a>, l: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_in(rv(x.0), x.1, ev(*l), cx@, aggsv(old(aggs)@)),
    decreases l, 9int,
{
    let ghost g0 = aggs@;
    match l {
        Expr::Bin(BinOp::Comma, s, last) => match bind_in_exec(x, s, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => {
                let ghost g1 = aggs@;
                match bind_exec(last, cx, aggs) {
                    Err(e) => Err(e),
                    Ok(b) => match b_bin_exec(BinOp::Eq, (copy_expr(&x.0), x.1), b, Ghost(g0), Ghost(aggs@)) {
                        Err(e) => Err(e),
                        Ok(b) => b_bin_exec(BinOp::Or, a, b, Ghost(g1), Ghost(aggs@)),
                    },
                }
            },
        },
        _ => match bind_exec(l, cx, aggs) {
            Err(e) => Err(e),
            Ok(b) => b_bin_exec(BinOp::Eq, (copy_expr(&x.0), x.1), b, Ghost(g0), Ghost(aggs@)),
        },
    }
}

fn bind_coalesce_exec<'a>(l: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_coalesce(ev(*l), cx@, aggsv(old(aggs)@)),
    decreases l, 9int,
{
    match l {
        Expr::Bin(BinOp::Comma, s, last) => match bind_coalesce_exec(s, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => {
                let ghost g1 = aggs@;
                match bind_exec(last, cx, aggs) {
                    Err(e) => Err(e),
                    Ok(b) => b_coalesce_exec(a, b, Ghost(g1), Ghost(aggs@)),
                }
            },
        },
        _ => bind_exec(l, cx, aggs),
    }
}

/// Which shape a list of arguments has in the tree with views is the one that it has in the tree.
proof fn lemma_shape(x: PExpr)
    ensures
        x matches Expr::Bin(o, l, r) ==> ev(x) == Expr::Bin(o, Box::new(ev(*l)), Box::new(ev(*r))),
        x is Bin <==> ev(x) is Bin,
        x matches Expr::Type(t) ==> ev(x) == Expr::<Name>::Type(t),
        x is Type <==> ev(x) is Type,
{
}

proof fn lemma_cast(x: SExpr, cx: Cx, aggs: Seq<SAgg>)
    ensures
        bind_cast(x, cx, aggs) == match x {
            Expr::Bin(BinOp::As, e, t) => if *t is Type {
                match bind(*e, cx, aggs) {
                    Err(e) => Err::<Bound, SqlErr>(e),
                    Ok(b) => Ok(b_cast(b, t->Type_0)),
                }
            } else {
                Err(SqlErr::Syntax)
            },
            _ => Err(SqlErr::Syntax),
        },
{
}

fn bind_cast_exec<'a>(x: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_cast(ev(*x), cx@, aggsv(old(aggs)@)),
    decreases x, 9int,
{
    hide(b_cast);
    hide(bind_cast);
    proof {
        lemma_shape(*x);
        lemma_cast(ev(*x), cx@, aggsv(aggs@));
    }
    if let Expr::Bin(BinOp::As, e, t) = x {
        proof {
            lemma_shape(**t);
        }
        if let Expr::Type(t) = &**t {
            return match bind_exec(e, cx, aggs) {
                Err(e) => Err(e),
                Ok(b) => Ok(b_cast_exec(b, *t, Ghost(aggs@))),
            };
        }
    }
    Err(SqlErr::Syntax)
}

/// The answer of `bind_args` for three arguments.
spec fn three(f: Fun3, a: SExpr, b: SExpr, c: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound> {
    if f is NullIf {
        Err(SqlErr::Syntax)
    } else {
        match bind(a, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => match bind(b, cx, a.aggs) {
                Err(e) => Err(e),
                Ok(b) => match bind(c, cx, b.aggs) {
                    Err(e) => Err(e),
                    Ok(c) => b_fun3(f, a, b, c),
                },
            },
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_three(f: Fun3, a: SExpr, b: SExpr, c: SExpr, cx: Cx, aggs: Seq<SAgg>)
    ensures
        bind_args(f, Expr::Bin(BinOp::Comma, Box::new(Expr::Bin(BinOp::Comma, Box::new(a), Box::new(b))), Box::new(c)), cx, aggs) == three(f, a, b, c, cx, aggs),
{
    hide(b_bin);
    hide(b_sub);
    hide(b_lit);
    hide(b_outer);
    hide(b_not);
    hide(b_among);
    hide(resolve);
    hide(repeats);
    hide(fits);
    hide(b_fun3);
    hide(may_lack);
    let l = Expr::<Seq<u8>>::Bin(BinOp::Comma, Box::new(a), Box::new(b));
    let x = Expr::<Seq<u8>>::Bin(BinOp::Comma, Box::new(l), Box::new(c));
    assert(x is Bin && x->Bin_0 is Comma && *x->Bin_1 == l && *x->Bin_2 == c);
    assert(l is Bin && l->Bin_0 is Comma && *l->Bin_1 == a && *l->Bin_2 == b);
}

/// Of two.
proof fn lemma_two(f: Fun3, a: SExpr, b: SExpr, cx: Cx, aggs: Seq<SAgg>)
    requires
        !(a matches Expr::Bin(BinOp::Comma, _, _)),
    ensures
        bind_args(f, Expr::Bin(BinOp::Comma, Box::new(a), Box::new(b)), cx, aggs) == match may_lack(f) {
            None => Err::<Bound, SqlErr>(SqlErr::Syntax),
            Some(c) => match bind(a, cx, aggs) {
                Err(e) => Err(e),
                Ok(a) => match bind(b, cx, a.aggs) {
                    Err(e) => Err(e),
                    Ok(b) => b_fun3(f, a, b, Bound { e: RExpr::Lit(c), ty: ty_of(c), aggs: b.aggs }),
                },
            },
        },
{
    hide(b_fun3);
}

proof fn lemma_one(f: Fun3, x: SExpr, cx: Cx, aggs: Seq<SAgg>)
    requires
        !(x matches Expr::Bin(BinOp::Comma, _, _)),
    ensures
        bind_args(f, x, cx, aggs) == Err::<Bound, SqlErr>(SqlErr::Syntax),
{
}

/// A call of a function of two or three arguments.
#[verifier::spinoff_prover]
fn bind_args_exec<'a>(f: Fun3, x: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_args(f, ev(*x), cx@, aggsv(old(aggs)@)),
    decreases x, 9int,
{
    hide(b_fun3);
    hide(bind_args);
    let ghost g0 = aggsv(aggs@);
    proof {
        lemma_shape(*x);
    }
    let (l, last) = match x {
        Expr::Bin(BinOp::Comma, l, last) => (l, last),
        _ => {
            proof {
                lemma_one(f, ev(*x), cx@, g0);
            }
            return Err(SqlErr::Syntax);
        },
    };
    proof {
        lemma_shape(**l);
    }
    if let Expr::Bin(BinOp::Comma, a, b) = &**l {
        proof {
            lemma_three(f, ev(**a), ev(**b), ev(**last), cx@, g0);
        }
        if matches!(f, Fun3::NullIf) {
            return Err(SqlErr::Syntax);
        }
        let a = bind_exec(a, cx, aggs)?;
        let ghost g = aggs@;
        let b = bind_exec(b, cx, aggs)?;
        let ghost h = aggs@;
        let c = bind_exec(last, cx, aggs)?;
        return b_fun3_exec(f, a, b, c, Ghost(g), Ghost(h), Ghost(aggs@));
    }
    proof {
        lemma_two(f, ev(**l), ev(**last), cx@, g0);
    }
    let c = match f {
        Fun3::Substr => (RExpr::Lit(Val::Int(i64::MAX)), Some(Ty::Int)),
        Fun3::Replace => return Err(SqlErr::Syntax),
        Fun3::NullIf => (RExpr::Lit(Val::Null), None),
    };
    let a = bind_exec(l, cx, aggs)?;
    let ghost g = aggs@;
    let b = bind_exec(last, cx, aggs)?;
    b_fun3_exec(f, a, b, c, Ghost(g), Ghost(aggs@), Ghost(aggs@))
}

/// `CASE x` compares: the left end of the body.
fn case_of_exec(b: &PExpr) -> (r: &PExpr)
    ensures
        ev(*r) == case_of(ev(*b)),
        *r == *b || is_smaller_than(*r, *b),
    decreases b,
{
    match b {
        Expr::Bin(BinOp::When, l, _) => case_of_exec(l),
        _ => b,
    }
}

fn bind_case_exec<'a>(arms: &PExpr, x: Option<&Typed<'a>>, cx: &Env<'_, 'a>, els: Typed<'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_case(ev(*arms), otv(x), cx@, tb(els, old(aggs)@)),
    decreases arms, 9int,
{
    proof {
        reveal_with_fuel(ev, 3);
    }
    let ghost g0 = aggs@;
    let (before, arm): (Option<&PExpr>, &PExpr) = match arms {
        Expr::Bin(BinOp::When, l, r) => (Some(&**l), &**r),
        _ => (None, arms),
    };
    match arm {
        Expr::Bin(BinOp::Then, c, v) => {
            let v = bind_exec(v, cx, aggs)?;
            let c = bind_exec(c, cx, aggs)?;
            let c = b_when_exec(x, c, Ghost(aggs@))?;
            let r = b_if_exec(c.0, v, els, Ghost(g0), Ghost(aggs@))?;
            match before {
                Some(l) => if x.is_some() && !matches!(l, Expr::Bin(BinOp::When, _, _)) {
                    Ok(r)
                } else {
                    bind_case_exec(l, x, cx, r, aggs)
                },
                None => if x.is_some() {
                    Err(SqlErr::Syntax)
                } else {
                    Ok(r)
                },
            }
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// `body` of `CASE body END`, or of `CASE WHEN body END`.
fn bind_whole_case<'a>(of: bool, b: &Box<PExpr>, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind(Expr::Case(of, Box::new(ev(**b))), cx@, aggsv(old(aggs)@)),
    decreases **b, 10int,
{
    proof {
        reveal_with_fuel(ev, 2);
    }
    let (els, arms): (Typed, &PExpr) = match &**b {
        Expr::Bin(BinOp::Else, l, e) => (bind_exec(e, cx, aggs)?, &**l),
        x => ((RExpr::Lit(Val::Null), None), x),
    };
    if !of {
        return bind_case_exec(arms, None, cx, els, aggs);
    }
    let x = case_of_exec(arms);
    if repeats_exec(x) {
        return Err(SqlErr::TooMany);
    }
    let x = bind_exec(x, cx, aggs)?;
    bind_case_exec(arms, Some(&x), cx, els, aggs)
}

/// Binds the operand of a comparison that repeats it.
fn bind_operand<'a>(x: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == if repeats(ev(*x)) {
            Err(SqlErr::TooMany)
        } else {
            bind(ev(*x), cx@, aggsv(old(aggs)@))
        },
    decreases x, 9int,
{
    if repeats_exec(x) {
        Err(SqlErr::TooMany)
    } else {
        bind_exec(x, cx, aggs)
    }
}

/// A literal, a parameter or a subquery.
fn bind_atom<'a>(e: &PExpr, cx: &Env<'_, 'a>, Ghost(aggs): Ghost<Seq<Agg>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is Num || e is Str || e is Null || e is Bool || e is Type || e is Param || e is Sub,
    ensures
        boundv(r, aggs) == bind(ev(*e), cx@, aggsv(aggs)),
{
    hide(bind_call);
    match e {
        Expr::Num(n) => if *n <= i64::MAX as u64 {
            b_lit_exec(Val::Int(*n as i64), Ghost(aggs))
        } else {
            Err(SqlErr::OutOfRange)
        },
        Expr::Str(t) => b_lit_exec(Val::Text(copy_bytes(t.as_slice())), Ghost(aggs)),
        Expr::Null => b_lit_exec(Val::Null, Ghost(aggs)),
        Expr::Bool(b) => b_lit_exec(Val::Bool(*b), Ghost(aggs)),
        Expr::Type(_) => Err(SqlErr::Syntax),
        Expr::Param(n) => if 1 <= *n && *n <= cx.args.params.len() as u64 {
            let i = (*n - 1) as usize;
            assert(cx@.args.params[i as int] == cx.args.params@[i as int]@);
            b_lit_exec(cx.args.params[i].copy(), Ghost(aggs))
        } else {
            Err(SqlErr::NoSuchParam)
        },
        Expr::Sub(u, k) => b_sub_exec(*u, *k, cx, Ghost(aggs)),
        _ => Err(SqlErr::Syntax),
    }
}

/// NOT, minus and IS NULL.
fn bind_unary<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is Not || e is Neg || e is IsNull,
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 4int,
{
    hide(bind_call);
    proof {
        reveal_with_fuel(ev, 2);
        reveal_with_fuel(rv, 3);
    }
    match e {
        Expr::Not(x) => match bind_exec(x, cx, aggs) {
            Err(e) => Err(e),
            Ok((b, t)) => if fits_exec(t, Ty::Bool) {
                Ok((RExpr::Not(Box::new(b)), Some(Ty::Bool)))
            } else {
                Err(SqlErr::WrongType)
            },
        },
        Expr::Neg(x) => {
            if let Expr::Num(n) = &**x {
                if *n == 0x8000_0000_0000_0000 {
                    return b_lit_exec(Val::Int(i64::MIN), Ghost(aggs@));
                }
            }
            match bind_exec(x, cx, aggs) {
                Err(e) => Err(e),
                Ok((b, t)) => if fits_exec(t, Ty::Int) {
                    Ok((RExpr::Neg(Box::new(b)), Some(Ty::Int)))
                } else {
                    Err(SqlErr::WrongType)
                },
            }
        },
        Expr::IsNull(x, not) => match bind_exec(x, cx, aggs) {
            Err(e) => Err(e),
            Ok((b, _)) => {
                let i = RExpr::IsNull(Box::new(b));
                if *not {
                    Ok((RExpr::Not(Box::new(i)), Some(Ty::Bool)))
                } else {
                    Ok((i, Some(Ty::Bool)))
                }
            },
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// An aggregate.
fn bind_aggregate<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is CountStar || e is Agg,
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 4int,
{
    hide(bind_call);
    proof {
        reveal_with_fuel(ev, 2);
        reveal_with_fuel(rv, 3);
    }
    match e {
        Expr::CountStar => b_agg_exec(cx, AggFn::Count, RExpr::Lit(Val::Bool(true)), Some(Ty::Int), aggs),
        Expr::Agg(f, x) => {
            let inner = Env { scope: cx.scope, args: cx.args, group: None, cols: cx.cols };
            let mut none: Vec<Agg> = Vec::new();
            assert(aggsv(none@) =~= Seq::empty());
            match bind_exec(x, &inner, &mut none) {
                Err(e) => Err(e),
                Ok((b, t)) => if names_col_exec(x) && cols_below_exec(&b, 0) {
                    Err(SqlErr::NotGrouped)
                } else {
                    match agg_ty_exec(*f, t) {
                        Err(e) => Err(e),
                        Ok(t) => b_agg_exec(cx, *f, b, t, aggs),
                    }
                },
            }
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// A call of a function.
#[verifier::spinoff_prover]
fn bind_call_exec<'a>(f: &Vec<u8>, x: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_call(f@, ev(*x), cx@, aggsv(old(aggs)@)),
    decreases x, 10int,
{
    hide(b_fun);
    hide(fun_of);
    hide(fun3_of);
    if same(f.as_slice(), b"coalesce") {
        bind_coalesce_exec(x, cx, aggs)
    } else if same(f.as_slice(), b"cast") {
        bind_cast_exec(x, cx, aggs)
    } else if let Some(f) = fun3_of_exec(f) {
        bind_args_exec(f, x, cx, aggs)
    } else {
        match fun_of_exec(f) {
            None => Err(SqlErr::Syntax),
            Some(f) => {
                let b = bind_exec(x, cx, aggs)?;
                b_fun_exec(f, b, Ghost(aggs@))
            },
        }
    }
}

/// Binds `e`; the aggregates it finds are appended to `aggs`.
#[verifier::spinoff_prover]
pub fn bind_exec<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 5int,
{
    hide(bind_call);
    proof {
        reveal_with_fuel(ev, 2);
        reveal_with_fuel(rv, 3);
    }
    match e {
        Expr::Num(_) | Expr::Str(_) | Expr::Null | Expr::Bool(_) | Expr::Type(_) | Expr::Param(_) | Expr::Sub(_, _) => bind_atom(e, cx, Ghost(aggs@)),
        Expr::Col(q, c) => bind_col(q, c, cx, Ghost(aggs@)),
        Expr::Paren(x) => bind_exec(x, cx, aggs),
        Expr::Not(_) | Expr::Neg(_) | Expr::IsNull(_, _) => bind_unary(e, cx, aggs),
        Expr::Bin(o, l, r) => {
            let a = bind_exec(l, cx, aggs)?;
            let ghost g = aggs@;
            let b = bind_exec(r, cx, aggs)?;
            b_bin_exec(*o, a, b, Ghost(g), Ghost(aggs@))
        },
        Expr::CountStar | Expr::Agg(_, _) => bind_aggregate(e, cx, aggs),
        _ => bind_more(e, cx, aggs),
    }
}

#[verifier::spinoff_prover]
fn bind_between<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is Between,
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 3int,
{
    hide(b_bin);
    hide(repeats);
    match e {
        Expr::Between(x, not, l, r) => {
            let x = bind_operand(x, cx, aggs)?;
            let ghost g = aggs@;
            let a = bind_exec(l, cx, aggs)?;
            let ghost h = aggs@;
            let b = bind_exec(r, cx, aggs)?;
            let y = (copy_expr(&x.0), x.1);
            let p = b_bin_exec(BinOp::Ge, x, a, Ghost(g), Ghost(h));
            let q = b_bin_exec(BinOp::Le, y, b, Ghost(g), Ghost(aggs@));
            match (p, q) {
                (Err(e), _) => Err(e),
                (_, Err(e)) => Err(e),
                (Ok(p), Ok(q)) => Ok((b_not_exec(*not, RExpr::Bin(BinOp::And, Box::new(p.0), Box::new(q.0))), Some(Ty::Bool))),
            }
        },
        _ => Err(SqlErr::Syntax),
    }
}

fn bind_membership<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is In,
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 3int,
{
    hide(b_bin);
    hide(repeats);
    hide(b_sub);
    hide(b_among);
    match e {
        Expr::In(x, not, l) => {
            let a = bind_operand(x, cx, aggs)?;
            let b = match &**l {
                Expr::Sub(Use::List, k) => {
                    assert(ev(**l) == Expr::<Name>::Sub(Use::List, *k));
                    b_among_exec(a, *k, cx.args, Ghost(aggs@))?
                },
                _ => bind_in_exec(&a, l, cx, aggs)?,
            };
            Ok((b_not_exec(*not, b.0), b.1))
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// The comparisons that are not a `Bin`, CASE and functions.
#[verifier::spinoff_prover]
fn bind_more<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    requires
        e is NotLike || e is In || e is Between || e is Case || e is Call,
    ensures
        boundv(r, final(aggs)@) == bind(ev(*e), cx@, aggsv(old(aggs)@)),
    decreases e, 4int,
{
    hide(bind_coalesce);
    hide(bind_cast);
    hide(bind_args);
    hide(fun_of);
    hide(fun3_of);
    hide(b_fun);
    hide(b_bin);
    hide(repeats);
    match e {
        Expr::NotLike(l, r) => {
            let a = bind_exec(l, cx, aggs)?;
            let ghost g = aggs@;
            let b = bind_exec(r, cx, aggs)?;
            let x = b_bin_exec(BinOp::Like, a, b, Ghost(g), Ghost(aggs@))?;
            Ok((b_not_exec(true, x.0), x.1))
        },
        Expr::In(_, _, _) => bind_membership(e, cx, aggs),
        Expr::Between(_, _, _, _) => bind_between(e, cx, aggs),
        Expr::Case(of, b) => bind_whole_case(*of, b, cx, aggs),
        Expr::Call(f, x) => bind_call_exec(f, x, cx, aggs),
        _ => Err(SqlErr::Syntax),
    }
}

pub fn bind_as_exec<'a>(e: &PExpr, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>, want: Ty) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_as(ev(*e), cx@, aggsv(old(aggs)@), want),
{
    match bind_exec(e, cx, aggs) {
        Err(e) => Err(e),
        Ok((b, t)) => if fits_exec(t, want) {
            Ok((b, t))
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

pub fn bind_cond_exec<'a>(w: &Option<PExpr>, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == bind_cond(oev(*w), cx@, aggsv(old(aggs)@)),
{
    match w {
        None => Ok((RExpr::Lit(Val::Bool(true)), Some(Ty::Bool))),
        Some(e) => bind_as_exec(e, cx, aggs, Ty::Bool),
    }
}

/// `bind_cond` where no aggregate can be.
pub fn bind_plain<'a>(w: &Option<PExpr>, cx: &Env<'_, 'a>) -> (r: Result<XExpr<'a>, SqlErr>)
    requires
        cx.group is None,
    ensures
        match r {
            Ok(e) => bind_cond(oev(*w), cx@, Seq::empty()) matches Ok(b) && b.e == rv(e),
            Err(e) => bind_cond(oev(*w), cx@, Seq::empty()) == Err::<Bound, SqlErr>(e),
        },
{
    let mut none: Vec<Agg> = Vec::new();
    assert(aggsv(none@) =~= Seq::empty());
    match bind_cond_exec(w, cx, &mut none) {
        Ok((e, _)) => Ok(e),
        Err(e) => Err(e),
    }
}

fn names_col_exec(e: &PExpr) -> (r: bool)
    ensures
        r == names_col(ev(*e)),
    decreases e,
{
    match e {
        Expr::Col(_, _) => true,
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Case(_, x) | Expr::Call(_, x) | Expr::Agg(_, x) => names_col_exec(x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) | Expr::In(l, _, r) => names_col_exec(l) || names_col_exec(r),
        Expr::Between(x, _, a, b) => names_col_exec(x) || names_col_exec(a) || names_col_exec(b),
        _ => false,
    }
}

fn has_agg_exec(e: &PExpr) -> (r: bool)
    ensures
        r == has_agg(ev(*e)),
    decreases e,
{
    match e {
        Expr::CountStar | Expr::Agg(_, _) => true,
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Case(_, x) | Expr::Call(_, x) => has_agg_exec(x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) | Expr::In(l, _, r) => has_agg_exec(l) || has_agg_exec(r),
        Expr::Between(x, _, a, b) => has_agg_exec(x) || has_agg_exec(a) || has_agg_exec(b),
        _ => false,
    }
}

// ---- FROM ----

pub struct Step<'a> {
    pub table: Vec<u8>,
    pub width: usize,
    pub to: usize,
    pub on: XExpr<'a>,
    pub left: bool,
    pub right: bool,
}

impl<'a> View for Step<'a> {
    type V = SStep;

    open spec fn view(&self) -> SStep {
        SStep { table: self.table@, width: self.width, to: self.to, on: rv(self.on), left: self.left, right: self.right }
    }
}

pub open spec fn stepsv(s: Seq<Step>) -> Seq<SStep> {
    s.map_values(|x: Step| x@)
}

pub struct From<'a> {
    pub tables: Vec<Vec<u8>>,
    pub base: usize,
    pub on: XExpr<'a>,
    pub steps: Vec<Step<'a>>,
    pub known: Vec<Vec<u8>>,
    pub scope: Vec<ScopeCol>,
}

impl<'a> View for From<'a> {
    type V = SFrom;

    open spec fn view(&self) -> SFrom {
        SFrom {
            tables: names(self.tables@),
            base: self.base,
            on: rv(self.on),
            steps: stepsv(self.steps@),
            known: names(self.known@),
            scope: scopev(self.scope@),
        }
    }
}

pub fn from0_exec<'a>() -> (r: From<'a>)
    ensures
        r@ == from0(),
{
    let r = From { tables: Vec::new(), base: 0, on: RExpr::Lit(Val::Bool(true)), steps: Vec::new(), known: Vec::new(), scope: Vec::new() };
    assert(r@.tables =~= Seq::empty());
    assert(r@.steps =~= Seq::empty());
    assert(r@.known =~= Seq::empty());
    assert(r@.scope =~= Seq::empty());
    r
}

fn has_name(ns: &Vec<Vec<u8>>, n: &Vec<u8>) -> (r: bool)
    ensures
        r == names(ns@).contains(n@),
{
    let mut i = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            forall|j: int| 0 <= j < i ==> names(ns@)[j] != n@,
        decreases ns@.len() - i,
    {
        if same(ns[i].as_slice(), n.as_slice()) {
            assert(names(ns@)[i as int] == n@);
            return true;
        }
        i += 1;
    }
    false
}

/// `sem::add_table`, the table being there with the schema `sc`.
#[verifier::spinoff_prover]
pub fn add_table_exec<'a>(f: From<'a>, t: &TableRef, on: &Option<PExpr>, kind: JoinKind, args: Args<'a>, sc: &Schema, Ghost(db): Ghost<SDb>) -> (r:
    Result<From<'a>, SqlErr>)
    requires
        db.dom().contains(t.table@),
        db[t.table@].schema == sc@,
    ensures
        match r {
            Ok(g) => add_table(f@, t@, oev(*on), kind, args@, db) == Ok::<SFrom, SqlErr>(g@) && added(f, g, t.table@, kind),
            Err(e) => add_table(f@, t@, oev(*on), kind, args@, db) == Err::<SFrom, SqlErr>(e),
        },
{
    hide(bind_cond);
    let n = match &t.alias {
        Some(a) => a,
        None => &t.table,
    };
    if has_name(&f.known, n) {
        return Err(SqlErr::DuplicateTable);
    }
    if f.known.len() >= MAX_JOIN {
        return Err(SqlErr::TooMany);
    }
    let From { mut tables, base, on: before, mut steps, mut known, mut scope } = f;
    push_scope(&mut scope, n, &sc.cols);
    let env = Env { scope: &scope, args, group: None, cols: None };
    let b = bind_plain(on, &env)?;
    let ghost k0 = known@;
    assert(stepsv(steps@).len() == steps@.len());
    known.push(copy_bytes(n.as_slice()));
    assert(names(known@) =~= names(k0).push(n@));
    let to = scope.len();
    let left = matches!(kind, JoinKind::Left | JoinKind::LeftOuter | JoinKind::Full | JoinKind::FullOuter);
    let right = matches!(kind, JoinKind::Right | JoinKind::RightOuter | JoinKind::Full | JoinKind::FullOuter);
    if left || right || steps.len() > 0 {
        let ghost s0 = steps@;
        steps.push(Step { table: copy_bytes(t.table.as_slice()), width: sc.cols.len(), to, on: b, left, right });
        assert(steps@.drop_last() =~= s0);
        assert(stepsv(steps@) =~= stepsv(s0).push(steps@.last()@));
        assert(scopev(scope@).len() == to);
        assert(sc@.cols.len() == sc.cols@.len());
        Ok(From { tables, base, on: before, steps, known, scope })
    } else {
        let ghost t0 = tables@;
        tables.push(copy_bytes(t.table.as_slice()));
        assert(names(tables@) =~= names(t0).push(t.table@));
        assert(scopev(scope@).len() == to);
        assert(stepsv(steps@).len() == 0);
        let on = if on.is_none() {
            before
        } else {
            RExpr::Bin(BinOp::And, Box::new(before), Box::new(b))
        };
        Ok(From { tables, base: to, on, steps, known, scope })
    }
}

/// Where `add_table` puts the table `n`.
pub open spec fn added(f: From, g: From, n: Name, kind: JoinKind) -> bool {
    if is_left(kind) || is_right(kind) || f.steps@.len() > 0 {
        &&& g@.tables == f@.tables
        &&& g.steps@.len() == f.steps@.len() + 1
        &&& g.steps@.drop_last() == f.steps@
        &&& g.steps@.last().table@ == n
    } else {
        g@.tables == f@.tables.push(n) && g.steps@ == f.steps@
    }
}

// ---- the rest of SELECT ----

pub open spec fn refsv(s: Seq<ColRef>) -> Seq<SColRef> {
    s.map_values(|x: ColRef| x@)
}

pub open spec fn itemsv(s: Seq<Item>) -> Seq<SItem> {
    s.map_values(|x: Item| x@)
}

pub open spec fn orderv(s: Seq<OrderItem>) -> Seq<SOrderItem> {
    s.map_values(|x: OrderItem| x@)
}

proof fn lemma_bind_group_err(g: Seq<SColRef>, sc: Scope, i: int)
    requires
        0 < i <= g.len(),
        bind_group(g.take(i), sc) is Err,
    ensures
        bind_group(g, sc) == bind_group(g.take(i), sc),
    decreases g.len(),
{
    if i == g.len() {
        assert(g.take(i) =~= g);
    } else {
        assert(g.drop_last().take(i) =~= g.take(i));
        lemma_bind_group_err(g.drop_last(), sc, i);
    }
}

fn bind_group_exec(g: &Vec<ColRef>, sc: &Vec<ScopeCol>) -> (r: Result<Vec<usize>, SqlErr>)
    ensures
        match r {
            Ok(v) => bind_group(refsv(g@), scopev(sc@)) == Ok::<Seq<usize>, SqlErr>(v@),
            Err(e) => bind_group(refsv(g@), scopev(sc@)) == Err::<Seq<usize>, SqlErr>(e),
        },
{
    let ghost w = refsv(g@);
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(w.take(0) =~= Seq::empty());
    while i < g.len()
        invariant
            i <= g@.len(),
            w == refsv(g@),
            bind_group(w.take(i as int), scopev(sc@)) == Ok::<Seq<usize>, SqlErr>(out@),
        decreases g@.len() - i,
    {
        assert(w.take(i + 1).drop_last() =~= w.take(i as int));
        assert(w.take(i + 1).last() == g@[i as int]@);
        match resolve_exec(sc, g[i].table.as_ref(), &g[i].name) {
            Err(e) => {
                proof {
                    lemma_bind_group_err(w, scopev(sc@), i + 1);
                }
                return Err(e);
            },
            Ok(c) => out.push(c),
        }
        i += 1;
    }
    assert(w.take(i as int) =~= w);
    Ok(out)
}

fn is_grouped_exec(q: &Select) -> (r: bool)
    ensures
        r == is_grouped(q@),
{
    if q.group.len() > 0 || q.having.is_some() {
        return true;
    }
    let mut i = 0;
    while i < q.items.len()
        invariant
            i <= q.items@.len(),
            forall|j: int| 0 <= j < i ==> !has_agg((#[trigger] q@.items[j]).e),
        decreases q.items@.len() - i,
    {
        assert(q@.items[i as int].e == ev(q.items@[i as int].e));
        if has_agg_exec(&q.items[i].e) {
            return true;
        }
        i += 1;
    }
    let mut i = 0;
    while i < q.order.len()
        invariant
            i <= q.order@.len(),
            forall|j: int| 0 <= j < i ==> !has_agg((#[trigger] q@.order[j]).e),
        decreases q.order@.len() - i,
    {
        assert(q@.order[i as int].e == ev(q.order@[i as int].e));
        if has_agg_exec(&q.order[i].e) {
            return true;
        }
        i += 1;
    }
    false
}

/// `sem::SOutList`, without its aggregates.
pub struct OutList<'a> {
    pub es: Vec<XExpr<'a>>,
    pub tys: Vec<OTy>,
    pub names: Vec<Vec<u8>>,
}

impl<'a> OutList<'a> {
    pub open spec fn with(&self, aggs: Seq<Agg>) -> SOutList {
        SOutList { es: rvs(self.es@), tys: self.tys@, names: names(self.names@), aggs: aggsv(aggs) }
    }
}

fn order_expr_exec<'a>(e: &'a PExpr, items: &'a Vec<Item>) -> (r: &'a PExpr)
    ensures
        ev(*r) == order_expr(ev(*e), itemsv(items@)),
{
    match e {
        Expr::Col(None, n) => {
            let ghost w = itemsv(items@);
            let mut i = 0;
            while i < items.len()
                invariant
                    i <= items@.len(),
                    w == itemsv(items@),
                    ev(*e) == Expr::<Name>::Col(None, n@),
                    find_alias(w, n@, 0) == find_alias(w, n@, i as int),
                decreases items@.len() - i,
            {
                assert(w[i as int] == items@[i as int]@);
                if let Some(a) = &items[i].alias {
                    if same(a.as_slice(), n.as_slice()) {
                        return &items[i].e;
                    }
                }
                i += 1;
            }
            e
        },
        _ => e,
    }
}

/// `sem::order_key`
fn order_key_exec<'a>(e: &PExpr, items: &Vec<Item>, cx: &Env<'_, 'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<Typed<'a>, SqlErr>)
    ensures
        boundv(r, final(aggs)@) == order_key(ev(*e), itemsv(items@), cx@, aggsv(old(aggs)@)),
{
    hide(bind);
    match e {
        Expr::Num(n) => {
            let (n, len, cols) = (*n, items.len() as u64, cx.scope.len() as u64);
            if 1 <= n && n <= len {
                let i = (n - 1) as usize;
                assert(itemsv(items@)[i as int] == items@[i as int]@);
                bind_exec(&items[i].e, cx, aggs)
            } else if len == 0 && 1 <= n && n <= cols && cx.group.is_none() {
                let i = (n - 1) as usize;
                assert(cx@.scope[i as int] == cx.scope@[i as int]@);
                Ok((RExpr::Col(i), Some(cx.scope[i].ty)))
            } else {
                Err(SqlErr::NoSuchColumn)
            }
        },
        _ => bind_exec(order_expr_exec(e, items), cx, aggs),
    }
}

fn bind_order_exec<'a>(o: &Vec<OrderItem>, items: &Vec<Item>, cx: &Env<'_, 'a>, l: &mut OutList<'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<
    (),
    SqlErr,
>)
    ensures
        match r {
            Ok(_) => bind_order(orderv(o@), itemsv(items@), cx@, old(l).with(old(aggs)@)) == Ok::<SOutList, SqlErr>(
                final(l).with(final(aggs)@),
            ) && final(l).es@.len() == old(l).es@.len() + o@.len(),
            Err(e) => bind_order(orderv(o@), itemsv(items@), cx@, old(l).with(old(aggs)@)) == Err::<SOutList, SqlErr>(e),
        },
{
    let ghost w = orderv(o@);
    let ghost want = bind_order(w, itemsv(items@), cx@, l.with(aggs@));
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < o.len()
        invariant
            i <= o@.len(),
            w == orderv(o@),
            want == bind_order(w, itemsv(items@), cx@, old(l).with(old(aggs)@)),
            l.es@.len() == old(l).es@.len() + i,
            want == bind_order(w.skip(i as int), itemsv(items@), cx@, l.with(aggs@)),
        decreases o@.len() - i,
    {
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(w.skip(i as int)[0] == o@[i as int]@);
        let (b, _) = order_key_exec(&o[i].e, items, cx, aggs)?;
        let ghost prev = l.es@;
        l.es.push(b);
        assert(rvs(l.es@) =~= rvs(prev).push(rv(b)));
        i += 1;
    }
    Ok(())
}

fn item_name_exec(i: &Item) -> (r: Vec<u8>)
    ensures
        r@ == item_name(i@),
{
    match &i.alias {
        Some(a) => copy_bytes(a.as_slice()),
        None => match &i.e {
            Expr::Col(_, c) => copy_bytes(c.as_slice()),
            _ => copy_bytes(b"?column?"),
        },
    }
}

fn bind_items_exec<'a>(items: &Vec<Item>, cx: &Env<'_, 'a>, l: &mut OutList<'a>, aggs: &mut Vec<Agg<'a>>) -> (r: Result<(), SqlErr>)
    ensures
        match r {
            Ok(_) => bind_items(itemsv(items@), cx@, old(l).with(old(aggs)@)) == Ok::<SOutList, SqlErr>(
                final(l).with(final(aggs)@),
            ) && final(l).es@.len() == old(l).es@.len() + items@.len(),
            Err(e) => bind_items(itemsv(items@), cx@, old(l).with(old(aggs)@)) == Err::<SOutList, SqlErr>(e),
        },
{
    let ghost w = itemsv(items@);
    let ghost want = bind_items(w, cx@, l.with(aggs@));
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < items.len()
        invariant
            i <= items@.len(),
            w == itemsv(items@),
            want == bind_items(w, cx@, old(l).with(old(aggs)@)),
            l.es@.len() == old(l).es@.len() + i,
            want == bind_items(w.skip(i as int), cx@, l.with(aggs@)),
        decreases items@.len() - i,
    {
        assert(w.skip(i as int).skip(1) =~= w.skip(i + 1));
        assert(w.skip(i as int)[0] == items@[i as int]@);
        let (b, t) = bind_exec(&items[i].e, cx, aggs)?;
        let ghost (e0, n0) = (l.es@, l.names@);
        l.es.push(b);
        l.tys.push(t);
        l.names.push(item_name_exec(&items[i]));
        assert(rvs(l.es@) =~= rvs(e0).push(rv(b)));
        assert(names(l.names@) =~= names(n0).push(item_name(items@[i as int]@)));
        i += 1;
    }
    Ok(())
}

/// `sem::bind_back`
pub fn bind_back_exec<'a>(items: &Vec<Item>, scope: &Vec<ScopeCol>, args: Args<'a>) -> (r: Result<OutList<'a>, SqlErr>)
    ensures
        match r {
            Ok(l) => bind_back(itemsv(items@), scopev(scope@), args@) matches Ok(w) && w.es == rvs(l.es@) && w.names == names(l.names@),
            Err(e) => bind_back(itemsv(items@), scopev(scope@), args@) == Err::<SOutList, SqlErr>(e),
        },
{
    let mut aggs: Vec<Agg> = Vec::new();
    assert(aggsv(aggs@) =~= Seq::empty());
    let mut l = OutList { es: Vec::new(), tys: Vec::new(), names: Vec::new() };
    assert(rvs(l.es@) =~= Seq::empty());
    assert(names(l.names@) =~= Seq::empty());
    assert(l.tys@ =~= Seq::empty());
    if items.len() == 0 {
        star_exec(scope, &mut l, Ghost(aggs@));
    } else {
        let cx = Env { scope, args, group: None, cols: None };
        assert(cx@ == Cx { scope: scopev(scope@), args: args@, group: None, cols: Seq::empty() });
        bind_items_exec(items, &cx, &mut l, &mut aggs)?;
    }
    Ok(l)
}

fn star_exec(sc: &Vec<ScopeCol>, l: &mut OutList, Ghost(aggs): Ghost<Seq<Agg>>)
    ensures
        final(l).with(aggs) == star_items(scopev(sc@), old(l).with(aggs)),
        final(l).es@.len() == old(l).es@.len() + sc@.len(),
{
    let ghost e0 = rvs(l.es@);
    let ghost n0 = names(l.names@);
    let ghost t0 = l.tys@;
    let mut i = 0;
    while i < sc.len()
        invariant
            i <= sc@.len(),
            l.es@.len() == e0.len() + i,
            l.names@.len() == n0.len() + i,
            l.tys@.len() == t0.len() + i,
            forall|j: int| 0 <= j < t0.len() ==> #[trigger] l.tys@[j] == t0[j],
            forall|j: int| t0.len() <= j < l.tys@.len() ==> #[trigger] l.tys@[j] == Some(sc@[j - t0.len()].ty),
            forall|j: int| 0 <= j < e0.len() ==> rv(#[trigger] l.es@[j]) == e0[j],
            forall|j: int| 0 <= j < n0.len() ==> (#[trigger] l.names@[j])@ == n0[j],
            forall|j: int| e0.len() <= j < l.es@.len() ==> rv(#[trigger] l.es@[j]) == RExpr::<Seq<u8>, Seq<SVal>>::Col((j - e0.len()) as usize),
            forall|j: int| n0.len() <= j < l.names@.len() ==> (#[trigger] l.names@[j])@ == sc@[j - n0.len()].name@,
        decreases sc@.len() - i,
    {
        l.es.push(RExpr::Col(i));
        l.tys.push(Some(sc[i].ty));
        l.names.push(copy_bytes(sc[i].name.as_slice()));
        i += 1;
    }
    proof {
        let s = scopev(sc@);
        assert(rvs(l.es@) =~= e0 + Seq::new(s.len(), |i: int| RExpr::Col(i as usize)));
        assert(l.tys@ =~= t0 + s.map_values(|c: SScopeCol| Some(c.col.ty)));
        assert(names(l.names@) =~= n0 + s.map_values(|c: SScopeCol| c.col.name));
    }
}

fn limit_val_exec(e: &PExpr, args: Args) -> (r: Result<u64, SqlErr>)
    ensures
        match r {
            Ok(n) => limit_val(ev(*e), args@) == Ok::<nat, SqlErr>(n as nat),
            Err(x) => limit_val(ev(*e), args@) == Err::<nat, SqlErr>(x),
        },
{
    match e {
        Expr::Num(n) => Ok(*n),
        Expr::Param(n) => if 1 <= *n && *n <= args.params.len() as u64 {
            let i = (*n - 1) as usize;
            assert(args@.params[i as int] == args.params@[i as int]@);
            match &args.params[i] {
                Val::Int(i) => if *i >= 0 {
                    Ok(*i as u64)
                } else {
                    Err(SqlErr::OutOfRange)
                },
                _ => Err(SqlErr::WrongType),
            }
        } else {
            Err(SqlErr::NoSuchParam)
        },
        _ => Err(SqlErr::WrongType),
    }
}

pub struct Window {
    pub skip: u64,
    pub take: Option<u64>,
}

impl View for Window {
    type V = SWindow;

    open spec fn view(&self) -> SWindow {
        SWindow {
            skip: self.skip as nat,
            take: match self.take {
                Some(n) => Some(n as nat),
                None => None,
            },
        }
    }
}

pub open spec fn limitv(l: Option<LimitC>) -> Option<SLimitC> {
    match l {
        Some(t) => Some(t@),
        None => None,
    }
}

fn bind_limit_exec(l: &Option<LimitC>, args: Args) -> (r: Result<Window, SqlErr>)
    ensures
        match r {
            Ok(w) => bind_limit(limitv(*l), args@) == Ok::<SWindow, SqlErr>(w@),
            Err(e) => bind_limit(limitv(*l), args@) == Err::<SWindow, SqlErr>(e),
        },
{
    match l {
        None => Ok(Window { skip: 0, take: None }),
        Some(l) => match limit_val_exec(&l.n, args) {
            Err(e) => Err(e),
            Ok(n) => match &l.off {
                None => Ok(Window { skip: 0, take: Some(n) }),
                Some(o) => match limit_val_exec(o, args) {
                    Err(e) => Err(e),
                    Ok(m) => Ok(Window { skip: m, take: Some(n) }),
                },
            },
        },
    }
}

pub struct Query<'a> {
    pub tables: Vec<Vec<u8>>,
    pub base: usize,
    pub on: XExpr<'a>,
    pub steps: Vec<Step<'a>>,
    pub pred: XExpr<'a>,
    pub group: Option<(Vec<usize>, Vec<Agg<'a>>)>,
    pub having: XExpr<'a>,
    pub out: Vec<XExpr<'a>>,
    pub desc: Vec<bool>,
    pub tys: Vec<OTy>,
    pub names: Vec<Vec<u8>>,
    pub distinct: bool,
    pub win: Window,
}

impl<'a> View for Query<'a> {
    type V = SQuery;

    open spec fn view(&self) -> SQuery {
        SQuery {
            tables: names(self.tables@),
            base: self.base,
            on: rv(self.on),
            steps: stepsv(self.steps@),
            pred: rv(self.pred),
            group: match self.group {
                Some(g) => Some((g.0@, aggsv(g.1@))),
                None => None,
            },
            having: rv(self.having),
            out: rvs(self.out@),
            desc: self.desc@,
            tys: self.tys@,
            names: names(self.names@),
            distinct: self.distinct,
            win: self.win@,
        }
    }
}

fn no_name() -> (r: Vec<u8>)
    ensures
        r@ == Seq::<u8>::empty(),
{
    let r: Vec<u8> = Vec::new();
    assert(r@ =~= Seq::empty());
    r
}

/// `sem::bind_ending`
#[verifier::spinoff_prover]
pub fn bind_ending_exec<'a>(order: &Vec<OrderItem>, limit: &Option<LimitC>, tys: Vec<OTy>, cols: Vec<Vec<u8>>, args: Args<'a>) -> (r: Result<Query<'a>, SqlErr>)
    ensures
        match r {
            Ok(b) => bind_ending(orderv(order@), limitv(*limit), tys@, names(cols@), args@) == Ok::<SQuery, SqlErr>(b@) && b.desc@.len()
                <= b.out@.len(),
            Err(e) => bind_ending(orderv(order@), limitv(*limit), tys@, names(cols@), args@) == Err::<SQuery, SqlErr>(e),
        },
{
    hide(bind_order);
    let ghost want = result_scope(tys@, names(cols@));
    let mut scope: Vec<ScopeCol> = Vec::with_capacity(tys.len());
    let mut i = 0;
    assert(scopev(scope@) =~= want.take(0));
    while i < tys.len()
        invariant
            i <= tys@.len(),
            want == result_scope(tys@, names(cols@)),
            scopev(scope@) == want.take(i as int),
        decreases tys@.len() - i,
    {
        let name = if i < cols.len() {
            copy_bytes(cols[i].as_slice())
        } else {
            no_name()
        };
        assert(name@ =~= if i < names(cols@).len() { names(cols@)[i as int] } else { Seq::empty() });
        let ty = match tys[i] {
            Some(t) => t,
            None => Ty::Int,
        };
        let c = ScopeCol { table: no_name(), name, ty, not_null: false, default: Val::Null };
        assert(c.table@ =~= Seq::empty());
        assert(c@ == want[i as int]);
        let ghost was = scope@;
        scope.push(c);
        assert(scopev(scope@) =~= scopev(was).push(c@));
        assert(want.take(i + 1) =~= want.take(i as int).push(want[i as int]));
        i += 1;
    }
    assert(want.take(i as int) =~= want);
    let cx = Env { scope: &scope, args, group: None, cols: None };
    assert(cx@ == Cx { scope: want, args: args@, group: None, cols: Seq::empty() });
    let none: Vec<Item> = Vec::new();
    assert(itemsv(none@) =~= Seq::empty());
    let mut aggs: Vec<Agg> = Vec::new();
    assert(aggsv(aggs@) =~= Seq::empty());
    let mut l = OutList { es: Vec::new(), tys: Vec::new(), names: Vec::new() };
    assert(rvs(l.es@) =~= Seq::empty());
    assert(names(l.names@) =~= Seq::empty());
    assert(l.tys@ =~= Seq::empty());
    bind_order_exec(order, &none, &cx, &mut l, &mut aggs)?;
    star_exec(&scope, &mut l, Ghost(aggs@));
    let win = bind_limit_exec(limit, args)?;
    let desc = desc_exec(order);
    let (tables, steps): (Vec<Vec<u8>>, Vec<Step>) = (Vec::new(), Vec::new());
    assert(names(tables@) =~= Seq::empty());
    assert(stepsv(steps@) =~= Seq::empty());
    Ok(
        Query {
            tables,
            base: 0,
            on: RExpr::Lit(Val::Bool(true)),
            steps,
            pred: RExpr::Lit(Val::Bool(true)),
            group: None,
            having: RExpr::Lit(Val::Bool(true)),
            out: l.es,
            desc,
            tys,
            names: cols,
            distinct: false,
            win,
        },
    )
}

pub fn same_val(a: &Value, b: &Value) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    proof {
        lemma_val_eq(a@, b@);
    }
    matches!(val_cmp_exec(a, b), core::cmp::Ordering::Equal)
}

fn same_expr(a: &XExpr, b: &XExpr) -> (r: bool)
    ensures
        r == (rv(*a) == rv(*b)),
    decreases a,
{
    match (a, b) {
        (RExpr::Lit(x), RExpr::Lit(y)) => same_val(x, y),
        (RExpr::Col(x), RExpr::Col(y)) => *x == *y,
        (RExpr::Not(x), RExpr::Not(y)) => same_expr(x, y),
        (RExpr::Neg(x), RExpr::Neg(y)) => same_expr(x, y),
        (RExpr::IsNull(x), RExpr::IsNull(y)) => same_expr(x, y),
        (RExpr::Bin(o, x, u), RExpr::Bin(p, y, v)) => *o == *p && same_expr(x, y) && same_expr(u, v),
        (RExpr::If(c, x, u), RExpr::If(d, y, v)) => same_expr(c, d) && same_expr(x, y) && same_expr(u, v),
        (RExpr::Fun3(f, c, x, u), RExpr::Fun3(g, d, y, v)) => *f == *g && same_expr(c, d) && same_expr(x, y) && same_expr(u, v),
        (RExpr::Coalesce(x, u), RExpr::Coalesce(y, v)) => same_expr(x, y) && same_expr(u, v),
        (RExpr::Fun(f, x), RExpr::Fun(g, y)) => *f == *g && same_expr(x, y),
        (RExpr::Among(x, vs), RExpr::Among(y, ws)) => same_expr(x, y) && vs.same(ws),
        _ => false,
    }
}

fn order_listed_exec(es: &Vec<XExpr>, k: usize) -> (r: bool)
    requires
        k <= es@.len(),
    ensures
        r == order_listed(rvs(es@), k as int),
{
    let ghost s = rvs(es@);
    let mut i = 0;
    while i < k
        invariant
            i <= k <= es@.len(),
            s == rvs(es@),
            forall|x: int| 0 <= x < i ==> #[trigger] s.skip(k as int).contains(s[x]),
        decreases k - i,
    {
        let mut j = k;
        let mut found = false;
        while j < es.len() && !found
            invariant
                i < k <= j <= es@.len(),
                s == rvs(es@),
                found ==> s.skip(k as int).contains(s[i as int]),
                !found ==> forall|x: int| k <= x < j ==> s[x] != s[i as int],
            decreases es@.len() - j + if found { 0int } else { 1 },
        {
            if same_expr(&es[i], &es[j]) {
                found = true;
                assert(s.skip(k as int)[j - k] == s[i as int]);
            } else {
                j += 1;
            }
        }
        if !found {
            assert(!s.skip(k as int).contains(s[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

fn desc_exec(o: &Vec<OrderItem>) -> (r: Vec<bool>)
    ensures
        r@ == desc_of(orderv(o@)),
{
    let mut out: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < o.len()
        invariant
            i <= o@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> out@[j] == desc_of(orderv(o@))[j],
        decreases o@.len() - i,
    {
        out.push(
            match o[i].dir {
                Some(d) => d,
                None => false,
            },
        );
        i += 1;
    }
    assert(out@ =~= desc_of(orderv(o@)));
    out
}

/// `sem::bind_select` after its FROM clause.
/// `sem::early`
pub fn early_exec<'a>(e: &XExpr<'a>, n: usize) -> (r: XExpr<'a>)
    ensures
        rv(r) == early(rv(*e), n),
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::And, l, r) => RExpr::Bin(BinOp::And, Box::new(early_exec(l, n)), Box::new(early_exec(r, n))),
        _ => if crate::plan::cols_below_exec(e, n) {
            crate::dml::copy_expr(e)
        } else {
            RExpr::Lit(Val::Bool(true))
        },
    }
}

/// The steps with what they take over from WHERE (`sem::step_with`).
fn steps_with<'a>(steps: Vec<Step<'a>>, w: &XExpr<'a>) -> (r: Vec<Step<'a>>)
    ensures
        stepsv(r@) == stepsv(steps@).map_values(|s: SStep| step_with(s, rv(*w))),
{
    let ghost all = steps@;
    let mut steps = steps;
    let mut out: Vec<Step> = Vec::new();
    let mut i = 0;
    let n = steps.len();
    while i < n
        invariant
            i <= n == all.len(),
            steps@ == all.skip(i as int),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == step_with(all[j]@, rv(*w)),
        decreases n - i,
    {
        let s = steps.remove(0);
        assert(s == all[i as int]);
        assert(steps@ =~= all.skip(i + 1));
        out.push(
            if s.left || s.right {
                s
            } else {
                let e = early_exec(w, s.to);
                Step { on: RExpr::Bin(BinOp::And, Box::new(s.on), Box::new(e)), ..s }
            },
        );
        i += 1;
    }
    assert(stepsv(out@) =~= stepsv(all).map_values(|s: SStep| step_with(s, rv(*w))));
    out
}

/// `sem::early_where`
fn early_where_exec<'a>(steps: &Vec<Step<'a>>, w: &XExpr<'a>) -> (r: XExpr<'a>)
    ensures
        rv(r) == early_where(stepsv(steps@), rv(*w)),
{
    let mut i = 0;
    while i < steps.len()
        invariant
            i <= steps@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] stepsv(steps@)[j]).right,
        decreases steps@.len() - i,
    {
        assert(stepsv(steps@)[i as int] == steps@[i as int]@);
        if steps[i].right {
            return RExpr::Lit(Val::Bool(true));
        }
        i += 1;
    }
    crate::dml::copy_expr(w)
}

/// The parts of a query that come from FROM and WHERE: `on`, `steps` and `pred`.
fn split_where<'a>(on: XExpr<'a>, base: usize, steps: Vec<Step<'a>>, w: XExpr<'a>) -> (r: (XExpr<'a>, Vec<Step<'a>>, XExpr<'a>))
    ensures
        rv(r.0) == RExpr::Bin(BinOp::And, Box::new(rv(on)), Box::new(early(early_where(stepsv(steps@), rv(w)), base))),
        stepsv(r.1@) == stepsv(steps@).map_values(|s: SStep| step_with(s, early_where(stepsv(steps@), rv(w)))),
        rv(r.2) == if steps@.len() == 0 {
            RExpr::Bin(BinOp::And, Box::new(rv(on)), Box::new(rv(w)))
        } else {
            rv(w)
        },
{
    let soon = early_where_exec(&steps, &w);
    let first = RExpr::Bin(BinOp::And, Box::new(crate::dml::copy_expr(&on)), Box::new(early_exec(&soon, base)));
    let none = steps.len() == 0;
    let steps = steps_with(steps, &soon);
    let pred = if none {
        RExpr::Bin(BinOp::And, Box::new(on), Box::new(w))
    } else {
        w
    };
    (first, steps, pred)
}

/// The steps of a query read the tables that those of its FROM do.
pub open spec fn same_steps(a: Seq<SStep>, b: Seq<SStep>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).table == b[i].table
}

pub fn bind_select_exec<'a>(q: &Select, f: From<'a>, args: Args<'a>, cols: &Vec<Hidden>, Ghost(db): Ghost<SDb>) -> (r: Result<
    (Query<'a>, Vec<ScopeCol>),
    SqlErr,
>)
    requires
        bind_from(q@, args@, db) == Ok::<SFrom, SqlErr>(f@),
    ensures
        match r {
            Ok((b, sc)) => scopev(sc@) == f@.scope && bind_select(q@, args@, cols@, db) == Ok::<SQuery, SqlErr>(b@) && b.desc@.len() <= b.out@.len() && b@.tables == f@.tables && same_steps(b@.steps, f@.steps),
            Err(e) => bind_select(q@, args@, cols@, db) == Err::<SQuery, SqlErr>(e),
        },
{
    let plain = Env { scope: &f.scope, args, group: None, cols: Some(cols) };
    let w = bind_plain(&q.wher, &plain)?;
    let g = bind_group_exec(&q.group, &f.scope)?;
    let grouped = is_grouped_exec(q);
    let cx = Env { scope: &f.scope, args, group: if grouped { Some(&g) } else { None }, cols: Some(cols) };
    let mut aggs: Vec<Agg> = Vec::new();
    assert(aggsv(aggs@) =~= Seq::empty());
    let (h, _) = bind_cond_exec(&q.having, &cx, &mut aggs)?;
    let mut l = OutList { es: Vec::new(), tys: Vec::new(), names: Vec::new() };
    assert(rvs(l.es@) =~= Seq::empty());
    assert(names(l.names@) =~= Seq::empty());
    assert(l.tys@ =~= Seq::empty());
    bind_order_exec(&q.order, &q.items, &cx, &mut l, &mut aggs)?;
    if q.items.len() == 0 {
        if q.from.is_none() {
            return Err(SqlErr::NoSuchTable);
        }
        if grouped {
            return Err(SqlErr::NotGrouped);
        }
        star_exec(&f.scope, &mut l, Ghost(aggs@));
    } else {
        bind_items_exec(&q.items, &cx, &mut l, &mut aggs)?;
    }
    let win = bind_limit_exec(&q.limit, args)?;
    let desc = desc_exec(&q.order);
    if q.distinct && !order_listed_exec(&l.es, q.order.len()) {
        return Err(SqlErr::NotGrouped);
    }
    let group = if grouped { Some((g, aggs)) } else { None };
    let From { tables, base, on, steps, known: _, scope } = f;
    let (on, steps, pred) = split_where(on, base, steps, w);
    let b = Query {
        tables,
        base,
        on,
        steps,
        pred,
        group,
        having: h,
        out: l.es,
        desc,
        tys: l.tys,
        names: l.names,
        distinct: q.distinct,
        win,
    };
    Ok((b, scope))
}

} // verus!
