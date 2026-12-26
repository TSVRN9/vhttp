//! Evaluation of resolved expressions, proved equal to `sem::eval`.
use crate::ast::*;
use crate::bind::same_val;
use crate::sem::*;
use crate::text::*;
use crate::val::*;
use crate::values::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub type XExpr<'a> = RExpr<Vec<u8>, &'a Values>;

pub open spec fn rv(e: XExpr) -> SRExpr
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v@),
        RExpr::Col(i) => RExpr::Col(i),
        RExpr::Not(x) => RExpr::Not(Box::new(rv(*x))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(rv(*x))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(rv(*x))),
        RExpr::Bin(o, l, r) => RExpr::Bin(o, Box::new(rv(*l)), Box::new(rv(*r))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(rv(*c)), Box::new(rv(*a)), Box::new(rv(*b))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(f, Box::new(rv(*c)), Box::new(rv(*a)), Box::new(rv(*b))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(rv(*a)), Box::new(rv(*b))),
        RExpr::Fun(f, x) => RExpr::Fun(f, Box::new(rv(*x))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(rv(*x)), vs@),
    }
}

pub open spec fn rvs(s: Seq<XExpr>) -> Seq<SRExpr> {
    s.map_values(|e: XExpr| rv(e))
}

/// The view of a value or an error.
pub open spec fn resv(r: Result<Value, SqlErr>) -> Res<SVal> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

pub open spec fn rowv(r: Result<Vec<Value>, SqlErr>) -> Res<SRow> {
    match r {
        Ok(v) => Ok(vals(v@)),
        Err(e) => Err(e),
    }
}

fn in_i64_exec(i: i128) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == in_i64(i as int),
{
    if i64::MIN as i128 <= i && i <= i64::MAX as i128 {
        Ok(Val::Int(i as i64))
    } else {
        Err(SqlErr::OutOfRange)
    }
}

fn abs_exec(x: i64) -> (r: u64)
    ensures
        r == abs(x as int),
{
    if x < 0 {
        (-(x as i128)) as u64
    } else {
        x as u64
    }
}

fn tdiv_exec(x: i64, y: i64) -> (r: i128)
    requires
        y != 0,
    ensures
        r == tdiv(x as int, y as int),
        -0x8000_0000_0000_0000 <= r <= 0x8000_0000_0000_0000,
{
    let a = abs_exec(x);
    let b = abs_exec(y);
    let q = a / b;
    assert(q <= a) by (nonlinear_arith)
        requires
            b > 0,
            q == a / b,
    ;
    if (x < 0) == (y < 0) {
        q as i128
    } else {
        -(q as i128)
    }
}

fn arith_exec(o: BinOp, x: i64, y: i64) -> (r: Result<Value, SqlErr>)
    requires
        is_arith(o),
    ensures
        resv(r) == arith(o, x as int, y as int),
{
    let a = x as i128;
    let b = y as i128;
    match o {
        BinOp::Add => in_i64_exec(a + b),
        BinOp::Sub => in_i64_exec(a - b),
        BinOp::Mul => {
            assert(-0x4000_0000_0000_0000_0000_0000_0000_0000 <= a * b <= 0x4000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
                requires
                    -0x8000_0000_0000_0000 <= a <= 0x7fff_ffff_ffff_ffff,
                    -0x8000_0000_0000_0000 <= b <= 0x7fff_ffff_ffff_ffff,
            ;
            in_i64_exec(a * b)
        },
        _ => {
            if y == 0 {
                return Err(SqlErr::DivisionByZero);
            }
            let q = tdiv_exec(x, y);
            match o {
                BinOp::Div => in_i64_exec(q),
                _ => {
                    assert(-0x4000_0000_0000_0000_0000_0000_0000_0000 <= b * q <= 0x4000_0000_0000_0000_0000_0000_0000_0000)
                        by (nonlinear_arith)
                        requires
                            -0x8000_0000_0000_0000 <= q <= 0x8000_0000_0000_0000,
                            -0x8000_0000_0000_0000 <= b <= 0x7fff_ffff_ffff_ffff,
                    ;
                    in_i64_exec(a - b * q)
                },
            }
        },
    }
}

fn cmp_holds_exec(o: BinOp, c: Ordering) -> (r: bool)
    ensures
        r == cmp_holds(o, c),
{
    let less = matches!(c, Ordering::Less);
    let equal = matches!(c, Ordering::Equal);
    match o {
        BinOp::Eq => equal,
        BinOp::Ne => !equal,
        BinOp::Lt => less,
        BinOp::Le => less || equal,
        BinOp::Gt => !less && !equal,
        _ => !less,
    }
}

pub fn ty_of_exec(v: &Value) -> (r: Option<Ty>)
    ensures
        r == ty_of(v@),
{
    match v {
        Val::Null => None,
        Val::Bool(_) => Some(Ty::Bool),
        Val::Int(_) => Some(Ty::Int),
        Val::Text(_) => Some(Ty::Text),
    }
}

pub fn is_arith_exec(o: BinOp) -> (r: bool)
    ensures
        r == is_arith(o),
{
    match o {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => true,
        _ => false,
    }
}

fn strict_op_exec(o: BinOp, a: &Value, b: &Value) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == strict_op(o, a@, b@),
{
    match (a, b) {
        (Val::Null, _) => return Ok(Val::Null),
        (_, Val::Null) => return Ok(Val::Null),
        _ => {},
    }
    if is_arith_exec(o) {
        match (a, b) {
            (Val::Int(x), Val::Int(y)) => arith_exec(o, *x, *y),
            _ => Err(SqlErr::WrongType),
        }
    } else if matches!(o, BinOp::Like) {
        match (a, b) {
            (Val::Text(t), Val::Text(p)) => Ok(Val::Bool(like_exec(t.as_slice(), p.as_slice()))),
            _ => Err(SqlErr::WrongType),
        }
    } else if matches!(o, BinOp::Cat) {
        match (a, b) {
            (Val::Text(t), Val::Text(p)) => match cat_exec(t.as_slice(), p.as_slice()) {
                Some(x) => Ok(Val::Text(x)),
                None => Err(SqlErr::OutOfRange),
            },
            _ => Err(SqlErr::WrongType),
        }
    } else {
        let same = match (a, b) {
            (Val::Bool(_), Val::Bool(_)) => true,
            (Val::Int(_), Val::Int(_)) => true,
            (Val::Text(_), Val::Text(_)) => true,
            _ => false,
        };
        if same {
            Ok(Val::Bool(cmp_holds_exec(o, val_cmp_exec(a, b))))
        } else {
            Err(SqlErr::WrongType)
        }
    }
}

fn fun_op_exec(f: Fun, a: Value) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == fun_op(f, a@),
{
    match (f, a) {
        (_, Val::Null) => Ok(Val::Null),
        (Fun::Abs, Val::Int(i)) => in_i64_exec(abs_exec(i) as i128),
        (Fun::Length, Val::Text(t)) => in_i64_exec(chars_exec(t.as_slice()) as i128),
        (Fun::Lower, Val::Text(t)) => Ok(Val::Text(lower_exec(t.as_slice()))),
        (Fun::Trim, Val::Text(t)) => Ok(Val::Text(trimmed(t.as_slice(), true, true))),
        (Fun::Ltrim, Val::Text(t)) => Ok(Val::Text(trimmed(t.as_slice(), true, false))),
        (Fun::Rtrim, Val::Text(t)) => Ok(Val::Text(trimmed(t.as_slice(), false, true))),
        (Fun::ToText, a) => Ok(match a {
            Val::Int(i) => Val::Text(signed_exec(i)),
            Val::Bool(true) => Val::Text(copy_bytes(b"true")),
            Val::Bool(false) => Val::Text(copy_bytes(b"false")),
            a => a,
        }),
        (Fun::ToInt, a) => match a {
            Val::Text(t) => match read_int_exec(t.as_slice()) {
                Ok(i) => Ok(Val::Int(i)),
                Err(e) => Err(e),
            },
            Val::Bool(b) => Ok(Val::Int(if b { 1 } else { 0 })),
            a => Ok(a),
        },
        (Fun::ToBool, a) => match a {
            Val::Text(t) => match read_bool_exec(t.as_slice()) {
                Ok(b) => Ok(Val::Bool(b)),
                Err(e) => Err(e),
            },
            Val::Int(i) => Ok(Val::Bool(i != 0)),
            a => Ok(a),
        },
        (Fun::Upper, Val::Text(t)) => Ok(Val::Text(upper_exec(t.as_slice()))),
        _ => Err(SqlErr::WrongType),
    }
}

fn fun3_op_exec(f: Fun3, a: Value, b: Value, c: Value) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == fun3_op(f, a@, b@, c@),
{
    if matches!(f, Fun3::NullIf) {
        return Ok(if same_val(&a, &b) { Val::Null } else { a });
    }
    match (&a, &b, &c) {
        (Val::Null, _, _) => return Ok(Val::Null),
        (_, Val::Null, _) => return Ok(Val::Null),
        (_, _, Val::Null) => return Ok(Val::Null),
        _ => {},
    }
    match (f, a, b, c) {
        (Fun3::Substr, Val::Text(t), Val::Int(i), Val::Int(n)) => if n < 0 {
            Err(SqlErr::OutOfRange)
        } else if n == i64::MAX {
            Ok(Val::Text(char_range_exec(t.as_slice(), i as i128, t.len() as i128 + 1)))
        } else {
            Ok(Val::Text(char_range_exec(t.as_slice(), i as i128, i as i128 + n as i128)))
        },
        (Fun3::Replace, Val::Text(t), Val::Text(p), Val::Text(q)) => match replaced_exec(t.as_slice(), p.as_slice(), q.as_slice()) {
            Some(x) => Ok(Val::Text(x)),
            None => Err(SqlErr::OutOfRange),
        },
        _ => Err(SqlErr::WrongType),
    }
}

/// What one side of AND or OR came to.
enum Side {
    Stop,
    Go,
    Null,
    Bad,
    Fail(SqlErr),
}

spec fn side(stop: bool, r: Res<SVal>) -> Side {
    match r {
        Ok(Val::Bool(b)) => if b == stop {
            Side::Stop
        } else {
            Side::Go
        },
        Ok(Val::Null) => Side::Null,
        Ok(_) => Side::Bad,
        Err(e) => Side::Fail(e),
    }
}

fn side_exec(stop: bool, r: Result<Value, SqlErr>) -> (s: Side)
    ensures
        s == side(stop, resv(r)),
{
    match r {
        Ok(Val::Bool(b)) => if b == stop {
            Side::Stop
        } else {
            Side::Go
        },
        Ok(Val::Null) => Side::Null,
        Ok(_) => Side::Bad,
        Err(e) => Side::Fail(e),
    }
}

/// The value itself, without a copy, when the expression is a literal or a column.
fn peek<'a>(e: &'a XExpr, row: &'a Vec<Value>) -> (r: Option<&'a Value>)
    ensures
        r matches Some(v) ==> eval(rv(*e), vals(row@)) == Ok::<SVal, SqlErr>(v@),
{
    match e {
        RExpr::Lit(v) => Some(v),
        RExpr::Col(i) => if *i < row.len() {
            Some(&row[*i])
        } else {
            None
        },
        _ => None,
    }
}

pub fn eval_exec(e: &XExpr, row: &Vec<Value>) -> (r: Result<Value, SqlErr>)
    ensures
        resv(r) == eval(rv(*e), vals(row@)),
    decreases *e,
{
    match e {
        RExpr::Lit(v) => Ok(v.copy()),
        RExpr::Col(i) => if *i < row.len() {
            Ok(row[*i].copy())
        } else {
            Err(SqlErr::NoSuchColumn)
        },
        RExpr::Not(x) => match eval_exec(x, row) {
            Ok(Val::Null) => Ok(Val::Null),
            Ok(Val::Bool(b)) => Ok(Val::Bool(!b)),
            Ok(_) => Err(SqlErr::WrongType),
            Err(e) => Err(e),
        },
        RExpr::Neg(x) => match eval_exec(x, row) {
            Ok(Val::Null) => Ok(Val::Null),
            Ok(Val::Int(i)) => in_i64_exec(-(i as i128)),
            Ok(_) => Err(SqlErr::WrongType),
            Err(e) => Err(e),
        },
        RExpr::IsNull(x) => match eval_exec(x, row) {
            Ok(Val::Null) => Ok(Val::Bool(true)),
            Ok(_) => Ok(Val::Bool(false)),
            Err(e) => Err(e),
        },
        RExpr::If(c, a, b) => match eval_exec(c, row) {
            Err(e) => Err(e),
            Ok(Val::Bool(true)) => eval_exec(a, row),
            Ok(Val::Bool(false)) | Ok(Val::Null) => eval_exec(b, row),
            Ok(_) => Err(SqlErr::WrongType),
        },
        RExpr::Coalesce(a, b) => match eval_exec(a, row) {
            Ok(Val::Null) => eval_exec(b, row),
            r => r,
        },
        RExpr::Fun(f, x) => match eval_exec(x, row) {
            Ok(v) => fun_op_exec(*f, v),
            Err(e) => Err(e),
        },
        RExpr::Fun3(f, a, b, c) => {
            let a = eval_exec(a, row)?;
            let b = eval_exec(b, row)?;
            let c = eval_exec(c, row)?;
            fun3_op_exec(*f, a, b, c)
        },
        RExpr::Among(x, vs) => match eval_exec(x, row) {
            Ok(v) => Ok(vs.among_exec(&v)),
            Err(e) => Err(e),
        },
        RExpr::Bin(o, l, r) => match *o {
            BinOp::And | BinOp::Or => {
                let stop = matches!(*o, BinOp::Or);
                let a = side_exec(stop, eval_exec(l, row));
                if let Side::Stop = a {
                    return Ok(Val::Bool(stop));
                }
                let b = side_exec(stop, eval_exec(r, row));
                match (a, b) {
                    (_, Side::Stop) => Ok(Val::Bool(stop)),
                    (Side::Fail(e), _) => Err(e),
                    (_, Side::Fail(e)) => Err(e),
                    (Side::Bad, _) | (_, Side::Bad) => Err(SqlErr::WrongType),
                    (Side::Null, _) | (_, Side::Null) => Ok(Val::Null),
                    _ => Ok(Val::Bool(!stop)),
                }
            },
            _ => match (peek(l, row), peek(r, row)) {
                (Some(a), Some(b)) => strict_op_exec(*o, a, b),
                (None, Some(b)) => match eval_exec(l, row) {
                    Ok(a) => strict_op_exec(*o, &a, b),
                    Err(e) => Err(e),
                },
                (Some(a), None) => match eval_exec(r, row) {
                    Ok(b) => strict_op_exec(*o, a, &b),
                    Err(e) => Err(e),
                },
                (None, None) => match eval_exec(l, row) {
                    Ok(a) => match eval_exec(r, row) {
                        Ok(b) => strict_op_exec(*o, &a, &b),
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                },
            },
        },
    }
}

pub fn holds_exec(e: &XExpr, row: &Vec<Value>) -> (r: Result<bool, SqlErr>)
    ensures
        r == holds(rv(*e), vals(row@)),
    decreases e,
{
    if let RExpr::Bin(BinOp::And, a, b) = e {
        let x = holds_exec(a, row);
        if let Ok(false) = x {
            return Ok(false);
        }
        let y = holds_exec(b, row);
        return match (x, y) {
            (_, Ok(false)) => Ok(false),
            (Err(e), _) => Err(e),
            (_, Err(e)) => Err(e),
            _ => Ok(true),
        };
    }
    match eval_exec(e, row) {
        Ok(Val::Bool(b)) => Ok(b),
        Ok(Val::Null) => Ok(false),
        Ok(_) => Err(SqlErr::WrongType),
        Err(e) => Err(e),
    }
}

/// An error at one expression is the error of all of them.
proof fn lemma_eval_all_err(es: Seq<SRExpr>, row: SRow, i: int)
    requires
        0 < i <= es.len(),
        eval_all(es.take(i), row) is Err,
    ensures
        eval_all(es, row) == eval_all(es.take(i), row),
    decreases es.len(),
{
    if i == es.len() {
        assert(es.take(i) =~= es);
    } else {
        assert(es.drop_last().take(i) =~= es.take(i));
        lemma_eval_all_err(es.drop_last(), row, i);
    }
}

pub fn eval_all_exec(es: &Vec<XExpr>, row: &Vec<Value>) -> (r: Result<Vec<Value>, SqlErr>)
    ensures
        rowv(r) == eval_all(rvs(es@), vals(row@)),
{
    let mut out: Vec<Value> = Vec::with_capacity(es.len());
    let ghost s = rvs(es@);
    let ghost w = vals(row@);
    let mut i = 0;
    assert(vals(out@) =~= Seq::empty());
    while i < es.len()
        invariant
            i <= es@.len(),
            s == rvs(es@),
            w == vals(row@),
            eval_all(s.take(i as int), w) == Ok::<SRow, SqlErr>(vals(out@)),
        decreases es@.len() - i,
    {
        let ghost t = s.take(i + 1);
        assert(t.drop_last() =~= s.take(i as int));
        assert(t.last() == rv(es@[i as int]));
        match eval_exec(&es[i], row) {
            Ok(v) => {
                let ghost prev = out@;
                out.push(v);
                assert(vals(out@) =~= vals(prev).push(v@));
            },
            Err(e) => {
                proof {
                    lemma_eval_all_err(s, w, i + 1);
                }
                return Err(e);
            },
        }
        i += 1;
    }
    assert(s.take(i as int) =~= s);
    Ok(out)
}

} // verus!
