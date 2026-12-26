//! The expression parser (precedence climbing) and the proof that it decides `grammar`'s expressions.
use crate::ast::*;
use crate::grammar::*;
use crate::syn::*;
use crate::val::copy_bytes;
use vstd::prelude::*;

verus! {

pub open spec fn tok_op(t: STok) -> Option<BinOp> {
    match t {
        Tok::K(K::Or) => Some(BinOp::Or),
        Tok::K(K::And) => Some(BinOp::And),
        Tok::K(K::Eq) => Some(BinOp::Eq),
        Tok::K(K::Ne) => Some(BinOp::Ne),
        Tok::K(K::Lt) => Some(BinOp::Lt),
        Tok::K(K::Le) => Some(BinOp::Le),
        Tok::K(K::Gt) => Some(BinOp::Gt),
        Tok::K(K::Ge) => Some(BinOp::Ge),
        Tok::K(K::Plus) => Some(BinOp::Add),
        Tok::K(K::Minus) => Some(BinOp::Sub),
        Tok::K(K::Bars) => Some(BinOp::Cat),
        Tok::K(K::As) => Some(BinOp::As),
        Tok::K(K::Star) => Some(BinOp::Mul),
        Tok::K(K::Slash) => Some(BinOp::Div),
        Tok::K(K::Percent) => Some(BinOp::Rem),
        Tok::K(K::Like) => Some(BinOp::Like),
        Tok::K(K::Comma) => Some(BinOp::Comma),
        Tok::K(K::Then) => Some(BinOp::Then),
        Tok::K(K::When) => Some(BinOp::When),
        Tok::K(K::Else) => Some(BinOp::Else),
        _ => None,
    }
}

pub open spec fn tok_agg(t: STok) -> Option<AggFn> {
    match t {
        Tok::K(K::Count) => Some(AggFn::Count),
        Tok::K(K::Sum) => Some(AggFn::Sum),
        Tok::K(K::Min) => Some(AggFn::Min),
        Tok::K(K::Max) => Some(AggFn::Max),
        Tok::K(K::Avg) => Some(AggFn::Avg),
        _ => None,
    }
}

/// The same aggregate of each value once. MIN and MAX have none: it would be the same.
pub open spec fn once(f: AggFn) -> Option<AggFn> {
    match f {
        AggFn::Count => Some(AggFn::CountDistinct),
        AggFn::Sum => Some(AggFn::SumDistinct),
        AggFn::Avg => Some(AggFn::AvgDistinct),
        _ => None,
    }
}

/// The least precedence, and what is below all.
const LOW: i32 = -3;

const NONE: i32 = -9;

/// One of the comparisons that are not a `Bin` follows.
spec fn is_tail(s: Seq<STok>) -> bool {
    starts(s, K::Is) || starts(s, K::In) || starts(s, K::Between) || (starts(s, K::Not) && (starts(s.skip(1), K::Like) || starts(
        s.skip(1),
        K::In,
    ) || starts(s.skip(1), K::Between)))
}

/// The precedence of the operator that `s` starts with, `NONE` when it starts with none.
spec fn hp(s: Seq<STok>) -> int {
    if s.len() == 0 {
        NONE as int
    } else if tok_op(s[0]) is Some {
        prec(tok_op(s[0])->0)
    } else if is_tail(s) {
        4
    } else {
        NONE as int
    }
}

pub open spec fn ext_expr(t: STok) -> bool {
    (tok_op(t) matches Some(o) && prec(o) >= 1) || t == Tok::<Name>::K(K::Is) || t == Tok::<Name>::K(K::Dot) || t == Tok::<Name>::K(
        K::LParen,
    ) || t == Tok::<Name>::K(K::Not) || t == Tok::<Name>::K(K::In) || t == Tok::<Name>::K(K::Between)
}

/// What makes a name before it something else than a column.
spec fn glue(s: Seq<STok>) -> bool {
    starts(s, K::Dot) || starts(s, K::LParen)
}

#[allow(dead_code)]
ghost enum Wrap {
    Paren,
    Not,
    Neg,
    Agg(AggFn),
    Case(bool),
    Call(Name),
}

spec fn wrapped(w: Wrap, e: SExpr) -> SExpr {
    match w {
        Wrap::Paren => Expr::Paren(Box::new(e)),
        Wrap::Not => Expr::Not(Box::new(e)),
        Wrap::Neg => Expr::Neg(Box::new(e)),
        Wrap::Agg(f) => Expr::Agg(f, Box::new(e)),
        Wrap::Case(b) => Expr::Case(b, Box::new(e)),
        Wrap::Call(f) => Expr::Call(f, Box::new(e)),
    }
}

/// How loose the operand may be, and what ends it.
spec fn inner(w: Wrap) -> int {
    match w {
        Wrap::Paren | Wrap::Agg(_) => 1,
        Wrap::Not => 3,
        Wrap::Neg => 7,
        Wrap::Case(_) => LOW as int,
        Wrap::Call(_) => 0,
    }
}

spec fn closer(w: Wrap) -> K {
    if w is Case {
        K::End
    } else {
        K::RParen
    }
}

/// The tokens before the operand.
spec fn opener(w: Wrap) -> Seq<STok> {
    match w {
        Wrap::Paren => k(K::LParen),
        Wrap::Not => k(K::Not),
        Wrap::Neg => k(K::Minus),
        Wrap::Agg(f) => y_agg(f),
        Wrap::Case(s) => if s { k(K::Case) } else { seq![Tok::K(K::Case), Tok::K(K::When)] },
        Wrap::Call(f) => seq![Tok::Id(f), Tok::K(K::LParen)],
    }
}

/// What a tree can start with that has one operand and a token before it.
spec fn wrap_at(s: Seq<STok>) -> Option<Wrap> {
    if starts(s, K::LParen) {
        Some(Wrap::Paren)
    } else if starts(s, K::Not) {
        Some(Wrap::Not)
    } else if starts(s, K::Minus) {
        Some(Wrap::Neg)
    } else if starts(s, K::Case) {
        Some(Wrap::Case(!starts(s.skip(1), K::When)))
    } else if s.len() > 0 && tok_agg(s[0]) is Some && starts(s.skip(1), K::LParen) && !is_count_star(s) {
        Some(Wrap::Agg(if once(tok_agg(s[0])->0) is Some && starts(s.skip(2), K::Distinct) {
            once(tok_agg(s[0])->0)->0
        } else {
            tok_agg(s[0])->0
        }))
    } else if s.len() > 0 && s[0] is Id && starts(s.skip(1), K::LParen) {
        Some(Wrap::Call(s[0]->Id_0))
    } else {
        None
    }
}

// A comparison that is not a `Bin`, without its left operand: there it has a NULL.

spec fn with_left(t: SExpr, e: SExpr) -> SExpr {
    match t {
        Expr::IsNull(_, n) => Expr::IsNull(Box::new(e), n),
        Expr::NotLike(_, r) => Expr::NotLike(Box::new(e), r),
        Expr::In(_, n, l) => Expr::In(Box::new(e), n, l),
        Expr::Between(_, n, a, b) => Expr::Between(Box::new(e), n, a, b),
        _ => t,
    }
}

spec fn y_tail(t: SExpr) -> Seq<STok> {
    match t {
        Expr::IsNull(_, n) => if n { seq![Tok::K(K::Is), Tok::K(K::Not), Tok::K(K::Null)] } else { seq![Tok::K(K::Is), Tok::K(K::Null)] },
        Expr::NotLike(_, r) => seq![Tok::K(K::Not), Tok::K(K::Like)] + y_expr(*r),
        Expr::In(_, n, l) => y_not(n) + (seq![Tok::K(K::In), Tok::K(K::LParen)] + (y_expr(*l) + k(K::RParen))),
        Expr::Between(_, n, a, b) => y_not(n) + (k(K::Between) + (y_expr(*a) + (k(K::And) + y_expr(*b)))),
        _ => Seq::empty(),
    }
}

/// The height of the other operands.
spec fn tail_height(t: SExpr) -> nat {
    match t {
        Expr::NotLike(_, r) => height(*r),
        Expr::In(_, _, l) => height(*l),
        Expr::Between(_, _, a, b) => larger(height(*a), height(*b)),
        _ => 0,
    }
}

spec fn tail_ok(t: SExpr) -> bool {
    match t {
        Expr::IsNull(x, _) => *x == Expr::<Name>::Null,
        Expr::NotLike(x, r) => *x == Expr::<Name>::Null && prec_ok(*r) && level(*r) > 4,
        Expr::In(x, _, l) => *x == Expr::<Name>::Null && prec_ok(*l) && level(*l) >= 0,
        Expr::Between(x, _, a, b) => *x == Expr::<Name>::Null && prec_ok(*a) && prec_ok(*b) && level(*a) > 4 && level(*b) > 4,
        _ => false,
    }
}

spec fn no_left() -> Box<SExpr> {
    Box::new(Expr::Null)
}

spec fn wrap(r: Option<(SExpr, Seq<STok>)>, w: Wrap) -> Option<(SExpr, Seq<STok>)> {
    match r {
        Some((e, t)) => Some((wrapped(w, e), t)),
        None => None,
    }
}

/// The same, when the operand is followed by `)`.
spec fn closed_by(r: Option<(SExpr, Seq<STok>)>, w: Wrap) -> Option<(SExpr, Seq<STok>)> {
    match r {
        Some((e, t)) => if starts(t, closer(w)) {
            Some((wrapped(w, e), t.skip(1)))
        } else {
            None
        },
        None => None,
    }
}

spec fn is_count_star(s: Seq<STok>) -> bool {
    s.len() >= 4 && s[0] == Tok::<Name>::K(K::Count) && s[1] == Tok::<Name>::K(K::LParen) && s[2] == Tok::<Name>::K(K::Star)
        && s[3] == Tok::<Name>::K(K::RParen)
}

/// An expression without operands.
spec fn atom(s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    if s.len() == 0 {
        None
    } else {
        match s[0] {
            Tok::Num(n) => Some((Expr::Num(n), s.skip(1))),
            Tok::Str(t) => Some((Expr::Str(t), s.skip(1))),
            Tok::Param(n) => Some((Expr::Param(n), s.skip(1))),
            Tok::Sub(u, k) => Some((Expr::Sub(u, k), s.skip(1))),
            Tok::K(K::Null) => Some((Expr::Null, s.skip(1))),
            Tok::K(K::True) => Some((Expr::Bool(true), s.skip(1))),
            Tok::K(K::False) => Some((Expr::Bool(false), s.skip(1))),
            Tok::K(K::Boolean) => Some((Expr::Type(Ty::Bool), s.skip(1))),
            Tok::K(K::Integer) => Some((Expr::Type(Ty::Int), s.skip(1))),
            Tok::K(K::Text) => Some((Expr::Type(Ty::Text), s.skip(1))),
            Tok::Id(a) => if s.len() >= 3 && s[1] == Tok::<Name>::K(K::Dot) && s[2] is Id {
                Some((Expr::Col(Some(a), s[2]->Id_0), s.skip(3)))
            } else {
                Some((Expr::Col(None, a), s.skip(1)))
            },
            _ => if is_count_star(s) {
                Some((Expr::CountStar, s.skip(4)))
            } else {
                None
            },
        }
    }
}

/// What the one recursive function `p_x` does: a whole expression, its start, or going on after an expression. (One
/// function, because Verus unfolds a mutually recursive one only when all of them are revealed.)
#[allow(dead_code)]
ghost enum Part {
    /// An expression whose loose operators have precedence `min` or more.
    Full(int),
    Pre(int),
    Loop(int, SExpr),
    /// What follows the left operand of a comparison that is not a `Bin`.
    Tail,
}

spec fn part_no(q: Part) -> int {
    match q {
        Part::Pre(_) | Part::Tail => 0,
        Part::Loop(_, _) => 1,
        Part::Full(_) => 2,
    }
}

/// `d` is the greatest height allowed for the result.
#[verifier::opaque]
spec fn p_x(q: Part, d: nat, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)>
    decreases d, part_no(q), s.len(),
{
    match q {
        Part::Full(min) => {
            if d == 0 {
                None
            } else {
                match p_x(Part::Pre(min), d, s) {
                    Some((e, r)) => p_x(Part::Loop(min, e), d, r),
                    None => None,
                }
            }
        },
        Part::Pre(min) => {
            if s.len() == 0 || d == 0 {
                None
            } else {
                match wrap_at(s) {
                    Some(w) => if w is Not && min > 3 {
                        None
                    } else if w is Not || w is Neg {
                        wrap(p_x(Part::Full(inner(w)), (d - 1) as nat, s.skip(1)), w)
                    } else {
                        closed_by(p_x(Part::Full(inner(w)), (d - 1) as nat, s.skip(opener(w).len() as int)), w)
                    },
                    None => atom(s),
                }
            }
        },
        Part::Loop(min, e) => {
            if s.len() == 0 {
                Some((e, s))
            } else if tok_op(s[0]) is Some && prec(tok_op(s[0])->0) >= min {
                let o = tok_op(s[0])->0;
                if height(e) >= d || chained(o, e) {
                    None
                } else {
                    match p_x(Part::Full(prec(o) + 1), (d - 1) as nat, s.skip(1)) {
                        Some((x, r)) => if r.len() < s.len() {
                            p_x(Part::Loop(min, Expr::Bin(o, Box::new(e), Box::new(x))), d, r)
                        } else {
                            None
                        },
                        None => None,
                    }
                }
            } else if is_tail(s) && min <= 4 {
                if height(e) >= d {
                    None
                } else {
                    match p_x(Part::Tail, d, s) {
                        Some((t, r)) => if r.len() < s.len() && hp(r) <= 4 {
                            p_x(Part::Loop(min, with_left(t, e)), d, r)
                        } else {
                            None
                        },
                        None => None,
                    }
                }
            } else {
                Some((e, s))
            }
        },
        Part::Tail => {
            let n = starts(s, K::Not);
            let u = if n { s.skip(1) } else { s };
            if d == 0 {
                None
            } else if starts(s, K::Is) {
                if starts(s.skip(1), K::Null) {
                    Some((Expr::IsNull(no_left(), false), s.skip(2)))
                } else if starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) {
                    Some((Expr::IsNull(no_left(), true), s.skip(3)))
                } else {
                    None
                }
            } else if starts(u, K::Like) {
                match p_x(Part::Full(5), (d - 1) as nat, u.skip(1)) {
                    Some((x, r)) => if n { Some((Expr::NotLike(no_left(), Box::new(x)), r)) } else { None },
                    None => None,
                }
            } else if starts(u, K::In) {
                if starts(u.skip(1), K::LParen) {
                    match p_x(Part::Full(0), (d - 1) as nat, u.skip(2)) {
                        Some((x, r)) => if starts(r, K::RParen) {
                            Some((Expr::In(no_left(), n, Box::new(x)), r.skip(1)))
                        } else {
                            None
                        },
                        None => None,
                    }
                } else {
                    None
                }
            } else if starts(u, K::Between) {
                match p_x(Part::Full(5), (d - 1) as nat, u.skip(1)) {
                    Some((a, r)) => if starts(r, K::And) {
                        match p_x(Part::Full(5), (d - 1) as nat, r.skip(1)) {
                            Some((b, q)) => Some((Expr::Between(no_left(), n, Box::new(a), Box::new(b)), q)),
                            None => None,
                        }
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                None
            }
        },
    }
}

#[verifier::inline]
spec fn p_e(min: int, d: nat, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    p_x(Part::Full(min), d, s)
}

#[verifier::inline]
spec fn p_pre(min: int, d: nat, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    p_x(Part::Pre(min), d, s)
}

#[verifier::inline]
spec fn p_loop(min: int, d: nat, e: SExpr, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    p_x(Part::Loop(min, e), d, s)
}

#[verifier::inline]
spec fn p_tail(d: nat, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    p_x(Part::Tail, d, s)
}

// ---- soundness ----

spec fn good(min: int, d: nat, s: Seq<STok>, e: SExpr, r: Seq<STok>) -> bool {
    &&& prec_ok(e)
    &&& height(e) <= d
    &&& level(e) >= min
    &&& s == y_expr(e) + r
}

// `p_x`, one case at a time.

proof fn u_full(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
    ensures
        p_e(min, d, s) == match p_pre(min, d, s) {
            Some((e, r)) => p_loop(min, d, e, r),
            None => None,
        },
{
    reveal(p_x);
}

proof fn u_zero(min: int, s: Seq<STok>)
    ensures
        p_e(min, 0, s) is None,
{
    reveal(p_x);
}

proof fn u_wrap(min: int, d: nat, s: Seq<STok>, w: Wrap)
    requires
        d > 0,
        wrap_at(s) == Some(w),
    ensures
        p_pre(min, d, s) == if w is Not && min > 3 {
            None
        } else if w is Not || w is Neg {
            wrap(p_e(inner(w), (d - 1) as nat, s.skip(1)), w)
        } else {
            closed_by(p_e(inner(w), (d - 1) as nat, s.skip(opener(w).len() as int)), w)
        },
{
    reveal(p_x);
}

proof fn u_atom(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        wrap_at(s) is None,
    ensures
        p_pre(min, d, s) == atom(s),
{
    reveal(p_x);
}

/// `p_loop` when an operator follows.
spec fn b_op(min: int, d: nat, e: SExpr, s: Seq<STok>, o: BinOp) -> Option<(SExpr, Seq<STok>)> {
    if height(e) >= d || chained(o, e) {
        None
    } else {
        match p_e(prec(o) + 1, (d - 1) as nat, s.skip(1)) {
            Some((x, r)) => if r.len() < s.len() {
                p_loop(min, d, Expr::Bin(o, Box::new(e), Box::new(x)), r)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `p_loop` when another comparison follows.
spec fn b_tail(min: int, d: nat, e: SExpr, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    if height(e) >= d {
        None
    } else {
        match p_tail(d, s) {
            Some((t, r)) => if r.len() < s.len() && hp(r) <= 4 {
                p_loop(min, d, with_left(t, e), r)
            } else {
                None
            },
            None => None,
        }
    }
}

proof fn u_op(min: int, d: nat, e: SExpr, s: Seq<STok>, o: BinOp)
    requires
        s.len() > 0,
        tok_op(s[0]) == Some(o),
        prec(o) >= min,
    ensures
        p_loop(min, d, e, s) == b_op(min, d, e, s, o),
{
    reveal(p_x);
}

proof fn u_tail(min: int, d: nat, e: SExpr, s: Seq<STok>)
    requires
        is_tail(s),
        min <= 4,
    ensures
        p_loop(min, d, e, s) == b_tail(min, d, e, s),
{
    reveal(p_x);
}

/// `p_tail`, `n` tokens in: after the keyword.
proof fn u_not_like(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::Not),
        starts(s.skip(1), K::Like),
    ensures
        p_tail(d, s) == match p_e(5, (d - 1) as nat, s.skip(1).skip(1)) {
            Some((x, r)) => Some((Expr::NotLike(no_left(), Box::new(x)), r)),
            None => None,
        },
{
    reveal(p_x);
}

spec fn after_not(s: Seq<STok>) -> Seq<STok> {
    if starts(s, K::Not) {
        s.skip(1)
    } else {
        s
    }
}

proof fn u_in(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(after_not(s), K::In),
    ensures
        p_tail(d, s) == if starts(after_not(s).skip(1), K::LParen) {
            match p_e(0, (d - 1) as nat, after_not(s).skip(2)) {
                Some((x, r)) => if starts(r, K::RParen) {
                    Some((Expr::In(no_left(), starts(s, K::Not), Box::new(x)), r.skip(1)))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
{
    reveal(p_x);
}

proof fn u_between(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(after_not(s), K::Between),
    ensures
        p_tail(d, s) == match p_e(5, (d - 1) as nat, after_not(s).skip(1)) {
            Some((a, r)) => if starts(r, K::And) {
                match p_e(5, (d - 1) as nat, r.skip(1)) {
                    Some((b, q)) => Some((Expr::Between(no_left(), starts(s, K::Not), Box::new(a), Box::new(b)), q)),
                    None => None,
                }
            } else {
                None
            },
            None => None,
        },
{
    reveal(p_x);
}

proof fn u_is(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::Is),
    ensures
        p_tail(d, s) == if starts(s.skip(1), K::Null) {
            Some((Expr::IsNull(no_left(), false), s.skip(2)))
        } else if starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) {
            Some((Expr::IsNull(no_left(), true), s.skip(3)))
        } else {
            None
        },
{
    reveal(p_x);
}

/// Nothing follows that extends a tree at precedence `min`.
proof fn u_stop(min: int, d: nat, e: SExpr, s: Seq<STok>)
    requires
        hp(s) < min,
    ensures
        p_loop(min, d, e, s) == Some((e, s)),
{
    reveal(p_x);
}

proof fn lemma_e_sound(min: int, d: nat, s: Seq<STok>)
    requires
        LOW <= min <= 7,
    ensures
        p_e(min, d, s) matches Some((e, r)) ==> good(min, d, s, e, r) && hp(r) < min,
    decreases d, 2int, s.len(),
{
    if d > 0 {
        u_full(min, d, s);
        lemma_pre_sound(min, d, s);
        if let Some((e, r)) = p_pre(min, d, s) {
            lemma_loop_sound(min, d, e, r);
        }
    } else {
        u_zero(min, s);
    }
}

proof fn lemma_atom_sound(min: int, d: nat, s: Seq<STok>)
    requires
        LOW <= min <= 7,
        d > 0,
    ensures
        atom(s) matches Some((e, r)) ==> good(min, d, s, e, r) && hp(r) <= level(e),
{
    if let Some((e, r)) = atom(s) {
        lemma_hp(r);
        assert(s =~= y_expr(e) + r);
    }
}

proof fn lemma_opener(s: Seq<STok>, w: Wrap)
    requires
        wrap_at(s) == Some(w),
    ensures
        opener(w).len() <= s.len(),
        s == opener(w) + s.skip(opener(w).len() as int),
{
    if s.len() > 1 {
        assert(s.skip(1)[0] == s[1]);
    }
    assert(s =~= opener(w) + s.skip(opener(w).len() as int));
}

/// `x`, enclosed.
#[verifier::spinoff_prover]
proof fn lemma_wrap_text(w: Wrap, x: SExpr, r: Seq<STok>)
    ensures
        y_expr(wrapped(w, x)) + r == opener(w) + (y_expr(x) + if w is Not || w is Neg { r } else { k(closer(w)) + r }),
{
    assert(y_expr(wrapped(w, x)) + r =~= opener(w) + (y_expr(x) + if w is Not || w is Neg { r } else { k(closer(w)) + r }));
}

proof fn lemma_pre_sound(min: int, d: nat, s: Seq<STok>)
    requires
        LOW <= min <= 7,
        d > 0,
    ensures
        p_pre(min, d, s) matches Some((e, r)) ==> good(min, d, s, e, r) && hp(r) <= level(e),
    decreases d, 0int, s.len(),
{
    hide(is_tail);
    let c = (d - 1) as nat;
    if let Some((e, r)) = p_pre(min, d, s) {
        lemma_hp(r);
    }
    if let Some(w) = wrap_at(s) {
        let n = opener(w).len() as int;
        u_wrap(min, d, s, w);
        lemma_opener(s, w);
        lemma_e_sound(inner(w), c, s.skip(n));
        if let Some((x, u)) = p_e(inner(w), c, s.skip(n)) {
            if w is Not || w is Neg {
                lemma_wrap_text(w, x, u);
            } else if starts(u, closer(w)) {
                lemma_uncons(u);
                lemma_wrap_text(w, x, u.skip(1));
            }
        }
    } else {
        u_atom(min, d, s);
        lemma_atom_sound(min, d, s);
    }
}

proof fn lemma_hp(s: Seq<STok>)
    ensures
        NONE <= hp(s) <= 6,
        hp(s) != 3,
        hp(s) == NONE || hp(s) >= LOW,
{
}

/// With the left operand put in.
#[verifier::spinoff_prover]
proof fn lemma_with_left(t: SExpr, e: SExpr, r: Seq<STok>)
    requires
        tail_ok(t),
    ensures
        ({
            let x = with_left(t, e);
            &&& level(x) == 4
            &&& prec_ok(e) && level(e) >= 4 ==> prec_ok(x)
            &&& height(x) == larger(height(e), tail_height(t)) + 1
            &&& y_expr(x) + r == y_expr(e) + (y_tail(t) + r)
        }),
{
    assert(y_expr(with_left(t, e)) == y_expr(e) + y_tail(t));
    lemma_assoc(y_expr(e), y_tail(t), r);
}

#[verifier::spinoff_prover]
proof fn lemma_not_like_sound(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::Not),
        starts(s.skip(1), K::Like),
    ensures
        p_tail(d, s) matches Some((t, r)) ==> tail_ok(t) && tail_height(t) < d && s == y_tail(t) + r && r.len() < s.len(),
    decreases d, 0int, 0nat,
{
    hide(prec_ok);
    hide(height);
    let c = (d - 1) as nat;
    let v = s.skip(1).skip(1);
    let h: Seq<STok> = seq![Tok::K(K::Not), Tok::K(K::Like)];
    u_not_like(d, s);
    assert(s.skip(1)[0] == s[1]);
    assert(s =~= h + v);
    lemma_e_sound(5, c, v);
    if let Some((x, r)) = p_e(5, c, v) {
        lemma_assoc(h, y_expr(x), r);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_in_sound(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(after_not(s), K::In),
    ensures
        p_tail(d, s) matches Some((t, r)) ==> tail_ok(t) && tail_height(t) < d && s == y_tail(t) + r && r.len() < s.len(),
    decreases d, 0int, 0nat,
{
    hide(prec_ok);
    hide(height);
    let c = (d - 1) as nat;
    let u = after_not(s);
    let n = y_not(starts(s, K::Not));
    assert(s =~= n + u);
    u_in(d, s);
    if starts(u.skip(1), K::LParen) {
        let v = u.skip(2);
        let h: Seq<STok> = seq![Tok::K(K::In), Tok::K(K::LParen)];
        assert(u.skip(1)[0] == u[1]);
        assert(u =~= h + v);
        lemma_e_sound(0, c, v);
        if let Some((x, r)) = p_e(0, c, v) {
            if starts(r, K::RParen) {
                let y = y_expr(x);
                let e = k(K::RParen);
                lemma_uncons(r);
                lemma_assoc(y, e, r.skip(1));
                lemma_assoc(h, y + e, r.skip(1));
                lemma_assoc(n, h + (y + e), r.skip(1));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_between_sound(d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(after_not(s), K::Between),
    ensures
        p_tail(d, s) matches Some((t, r)) ==> tail_ok(t) && tail_height(t) < d && s == y_tail(t) + r && r.len() < s.len(),
    decreases d, 0int, 0nat,
{
    hide(prec_ok);
    hide(height);
    let c = (d - 1) as nat;
    let u = after_not(s);
    let n = y_not(starts(s, K::Not));
    let h = k(K::Between);
    assert(s =~= n + u);
    u_between(d, s);
    lemma_uncons(u);
    lemma_e_sound(5, c, u.skip(1));
    if let Some((a, r)) = p_e(5, c, u.skip(1)) {
        if starts(r, K::And) {
            lemma_uncons(r);
            lemma_e_sound(5, c, r.skip(1));
            if let Some((b, q)) = p_e(5, c, r.skip(1)) {
                let (y, z, m) = (y_expr(a), y_expr(b), k(K::And));
                lemma_assoc(m, z, q);
                lemma_assoc(y, m + z, q);
                lemma_assoc(h, y + (m + z), q);
                lemma_assoc(n, h + (y + (m + z)), q);
            }
        }
    }
}

proof fn lemma_tail_sound(d: nat, s: Seq<STok>)
    requires
        is_tail(s),
    ensures
        p_tail(d, s) matches Some((t, r)) ==> tail_ok(t) && tail_height(t) < d && s == y_tail(t) + r && r.len() < s.len(),
    decreases d, 0int, 1nat,
{
    if d == 0 {
        reveal(p_x);
    } else if starts(s, K::Is) {
        u_is(d, s);
        if s.len() > 1 {
            assert(s.skip(1)[0] == s[1]);
        }
        if s.len() > 2 {
            assert(s.skip(2)[0] == s[2]);
        }
        if let Some((t, r)) = p_tail(d, s) {
            assert(s =~= y_tail(t) + r);
        }
    } else if starts(after_not(s), K::Like) {
        lemma_not_like_sound(d, s);
    } else if starts(after_not(s), K::In) {
        lemma_in_sound(d, s);
    } else {
        lemma_between_sound(d, s);
    }
}

proof fn lemma_bin_text(e: SExpr, o: BinOp, x: SExpr, r: Seq<STok>)
    ensures
        y_expr(Expr::Bin(o, Box::new(e), Box::new(x))) + r == y_expr(e) + (k(op_tok(o)) + (y_expr(x) + r)),
{
    lemma_assoc(y_expr(e) + k(op_tok(o)), y_expr(x), r);
    lemma_assoc(y_expr(e), k(op_tok(o)), y_expr(x) + r);
}

#[verifier::spinoff_prover]
proof fn lemma_loop_sound(min: int, d: nat, e: SExpr, s: Seq<STok>)
    requires
        LOW <= min <= 7,
        prec_ok(e),
        height(e) <= d,
        level(e) >= min,
        hp(s) <= level(e),
    ensures
        p_loop(min, d, e, s) matches Some((x, r)) ==> good(min, d, y_expr(e) + s, x, r) && hp(r) < min,
    decreases d, 1int, s.len(),
{
    hide(is_tail);
    hide(tail_ok);
    hide(y_tail);
    hide(with_left);
    hide(tail_height);
    hide(y_expr);
    if hp(s) < min {
        u_stop(min, d, e, s);
    } else if let Some(o) = tok_op(s[0]) {
        u_op(min, d, e, s, o);
        if height(e) < d && !chained(o, e) {
            lemma_e_sound(prec(o) + 1, (d - 1) as nat, s.skip(1));
            if let Some((x, r)) = p_e(prec(o) + 1, (d - 1) as nat, s.skip(1)) {
                if r.len() < s.len() {
                    let b = Expr::Bin(o, Box::new(e), Box::new(x));
                    lemma_uncons(s);
                    assert(s[0] == Tok::<Name>::K(op_tok(o)));
                    lemma_bin_text(e, o, x, r);
                    lemma_loop_sound(min, d, b, r);
                }
            }
        }
    } else {
        u_tail(min, d, e, s);
        lemma_tail_sound(d, s);
        if height(e) < d {
            if let Some((t, r)) = p_tail(d, s) {
                if hp(r) <= 4 {
                    lemma_with_left(t, e, r);
                    lemma_loop_sound(min, d, with_left(t, e), r);
                }
            }
        }
    }
}

// ---- completeness ----

proof fn lemma_y_len(e: SExpr)
    ensures
        y_expr(e).len() > 0,
        y_expr(e)[0] != Tok::<Name>::K(K::Primary),
        y_expr(e)[0] != Tok::<Name>::K(K::Unique),
        y_expr(e)[0] != Tok::<Name>::K(K::Check),
        y_expr(e)[0] != Tok::<Name>::K(K::Foreign),
        y_expr(e)[0] != Tok::<Name>::K(K::Star),
        y_expr(e)[0] != Tok::<Name>::K(K::Distinct),
        y_expr(e)[0] != Tok::<Name>::K(K::When),
    decreases e,
{
    match e {
        Expr::IsNull(x, _) | Expr::NotLike(x, _) | Expr::In(x, _, _) | Expr::Between(x, _, _, _) | Expr::Bin(_, x, _) => lemma_y_len(*x),
        _ => {},
    }
}

/// What the start of a tree with one enclosed operand parses to, given how the operand parses.
proof fn lemma_c_wrap(min: int, d: nat, w: Wrap, x: SExpr, r: Seq<STok>)
    requires
        d > 0,
        w is Not ==> min <= 3,
        ({
            let u = if w is Not || w is Neg { r } else { k(closer(w)) + r };
            p_e(inner(w), (d - 1) as nat, y_expr(x) + u) == Some((x, u))
        }),
    ensures
        p_e(min, d, y_expr(wrapped(w, x)) + r) == p_loop(min, d, wrapped(w, x), r),
{
    let s = y_expr(wrapped(w, x)) + r;
    let u = if w is Not || w is Neg { r } else { k(closer(w)) + r };
    let o = opener(w);
    lemma_wrap_text(w, x, r);
    lemma_y_len(x);
    assert(s.skip(o.len() as int) =~= y_expr(x) + u);
    assert((k(closer(w)) + r).skip(1) =~= r);
    assert(forall|i: int| 0 <= i < o.len() ==> s[i] == o[i]);
    assert(s.skip(1)[0] == s[1]);
    assert(s.len() > 2 ==> s.skip(2)[0] == s[2]);
    assert(s[o.len() as int] == y_expr(x)[0]);
    assert(wrap_at(s) == Some(w));
    u_full(min, d, s);
    u_wrap(min, d, s, w);
}

proof fn lemma_c_atom(min: int, d: nat, e: SExpr, r: Seq<STok>)
    requires
        d > 0,
        !glue(r),
        e is Num || e is Str || e is Null || e is Bool || e is Type || e is Param || e is Sub || e is Col || e is CountStar,
    ensures
        p_e(min, d, y_expr(e) + r) == p_loop(min, d, e, r),
{
    let s = y_expr(e) + r;
    assert(s[0] == y_expr(e)[0]);
    if s.len() > 1 {
        assert(s.skip(1)[0] == s[1]);
    }
    match e {
        Expr::Col(Some(t), a) => {
            assert(s.skip(3) =~= r);
        },
        Expr::CountStar => {
            assert(s.skip(4) =~= r);
        },
        _ => {
            assert(s.skip(1) =~= r);
        },
    }
    u_full(min, d, s);
    u_atom(min, d, s);
}

/// The text of a tail starts one.
proof fn lemma_tail_starts(t: SExpr, r: Seq<STok>)
    requires
        tail_ok(t),
    ensures
        hp(y_tail(t) + r) == 4,
        is_tail(y_tail(t) + r),
        tok_op((y_tail(t) + r)[0]) is None,
        !glue(y_tail(t) + r),
{
    let s = y_tail(t) + r;
    let y = y_tail(t);
    assert(s[0] == y[0]);
    assert(s.skip(1)[0] == s[1]);
    assert(s[1] == y[1]);
}

proof fn lemma_c_tail(min: int, d: nat, t: SExpr, x: SExpr, r: Seq<STok>)
    requires
        height(x) < d,
        min <= 4,
        hp(r) <= 4,
        tail_ok(t),
        p_tail(d, y_tail(t) + r) == Some((t, r)),
    ensures
        p_loop(min, d, x, y_tail(t) + r) == p_loop(min, d, with_left(t, x), r),
{
    lemma_tail_starts(t, r);
    assert(y_tail(t).len() > 0);
    u_tail(min, d, x, y_tail(t) + r);
}

proof fn lemma_c_bin(min: int, d: nat, o: BinOp, a: SExpr, b: SExpr, r: Seq<STok>)
    requires
        height(a) < d,
        !chained(o, a),
        min <= prec(o),
        p_e(prec(o) + 1, (d - 1) as nat, y_expr(b) + r) == Some((b, r)),
    ensures
        ({
            let e = Expr::Bin(o, Box::new(a), Box::new(b));
            let u = k(op_tok(o)) + (y_expr(b) + r);
            &&& p_loop(min, d, a, u) == p_loop(min, d, e, r)
            &&& y_expr(e) + r == y_expr(a) + u
            &&& hp(u) == prec(o) && !glue(u)
        }),
{
    let e = Expr::Bin(o, Box::new(a), Box::new(b));
    let v = y_expr(b) + r;
    let u = k(op_tok(o)) + v;
    assert(y_expr(e) + r =~= y_expr(a) + u);
    assert(u[0] == Tok::<Name>::K(op_tok(o)));
    assert(u.skip(1) =~= v);
    u_op(min, d, a, u, o);
}

/// No expression starts with `*`, so `SELECT *` is not a list; nor with DISTINCT.
pub proof fn lemma_star(e: SExpr)
    ensures
        y_expr(e).len() > 0,
        y_expr(e)[0] != Tok::<Name>::K(K::Star),
        y_expr(e)[0] != Tok::<Name>::K(K::Distinct),
{
    lemma_y_len(e);
}

/// The whole of an operand that nothing goes on with.
proof fn lemma_e_whole(min: int, d: nat, e: SExpr, r: Seq<STok>)
    requires
        LOW <= min <= level(e),
        prec_ok(e),
        height(e) <= d,
        hp(r) < min,
        !glue(r),
    ensures
        p_e(min, d, y_expr(e) + r) == Some((e, r)),
    decreases height(e), 3int,
{
    lemma_e_complete(min, d, e, r);
    u_stop(min, d, e, r);
}

#[verifier::spinoff_prover]
proof fn lemma_not_like_complete(d: nat, x: SExpr, r: Seq<STok>)
    requires
        prec_ok(x),
        level(x) > 4,
        height(x) < d,
        hp(r) <= 4,
        !glue(r),
    ensures
        ({
            let t = Expr::NotLike(no_left(), Box::new(x));
            p_tail(d, y_tail(t) + r) == Some((t, r))
        }),
    decreases height(x), 4int,
{
    hide(is_tail);
    hide(prec_ok);
    let h: Seq<STok> = seq![Tok::K(K::Not), Tok::K(K::Like)];
    let s = y_tail(Expr::NotLike(no_left(), Box::new(x))) + r;
    lemma_assoc(h, y_expr(x), r);
    lemma_e_whole(5, (d - 1) as nat, x, r);
    assert(s.skip(1)[0] == s[1]);
    assert(s.skip(1).skip(1) =~= y_expr(x) + r);
    u_not_like(d, s);
}

#[verifier::spinoff_prover]
proof fn lemma_in_complete(d: nat, n: bool, x: SExpr, r: Seq<STok>)
    requires
        prec_ok(x),
        level(x) >= 0,
        height(x) < d,
    ensures
        ({
            let t = Expr::In(no_left(), n, Box::new(x));
            p_tail(d, y_tail(t) + r) == Some((t, r))
        }),
    decreases height(x), 4int,
{
    hide(prec_ok);
    let h: Seq<STok> = seq![Tok::K(K::In), Tok::K(K::LParen)];
    let e = k(K::RParen);
    let y = y_expr(x);
    let s = y_tail(Expr::In(no_left(), n, Box::new(x))) + r;
    let u = h + (y + (e + r));
    lemma_assoc(y, e, r);
    lemma_assoc(h, y + e, r);
    lemma_assoc(y_not(n), h + (y + e), r);
    assert(s == y_not(n) + u);
    assert(u[0] == h[0]);
    assert(s[0] == if n { Tok::<Name>::K(K::Not) } else { h[0] });
    assert(after_not(s) =~= u);
    assert(u.skip(1)[0] == u[1] && u[1] == h[1]);
    assert(u.skip(2) =~= y + (e + r));
    assert((e + r).skip(1) =~= r);
    lemma_e_whole(0, (d - 1) as nat, x, e + r);
    u_in(d, s);
}

#[verifier::spinoff_prover]
proof fn lemma_between_complete(d: nat, n: bool, a: SExpr, b: SExpr, r: Seq<STok>)
    requires
        prec_ok(a),
        prec_ok(b),
        level(a) > 4,
        level(b) > 4,
        height(a) < d,
        height(b) < d,
        hp(r) <= 4,
        !glue(r),
    ensures
        ({
            let t = Expr::Between(no_left(), n, Box::new(a), Box::new(b));
            p_tail(d, y_tail(t) + r) == Some((t, r))
        }),
    decreases larger(height(a), height(b)), 4int,
{
    hide(prec_ok);
    let (h, m, y, z) = (k(K::Between), k(K::And), y_expr(a), y_expr(b));
    let s = y_tail(Expr::Between(no_left(), n, Box::new(a), Box::new(b))) + r;
    let v = m + (z + r);
    let u = h + (y + v);
    lemma_assoc(m, z, r);
    lemma_assoc(y, m + z, r);
    lemma_assoc(h, y + (m + z), r);
    lemma_assoc(y_not(n), h + (y + (m + z)), r);
    assert(s == y_not(n) + u);
    assert(u[0] == h[0]);
    assert(s[0] == if n { Tok::<Name>::K(K::Not) } else { h[0] });
    assert(after_not(s) =~= u);
    assert(u.skip(1) =~= y + v);
    assert(v.skip(1) =~= z + r);
    lemma_e_whole(5, (d - 1) as nat, b, r);
    lemma_e_whole(5, (d - 1) as nat, a, v);
    u_between(d, s);
}

/// `lemma_e_complete` for `x` with the tail `t`.
proof fn lemma_c_left(min: int, d: nat, t: SExpr, x: SExpr, r: Seq<STok>)
    requires
        tail_ok(t),
        LOW <= min <= 4,
        prec_ok(x),
        level(x) >= 4,
        larger(height(x), tail_height(t)) < d,
        hp(r) <= 4,
        !glue(r),
    ensures
        p_e(min, d, y_expr(with_left(t, x)) + r) == p_loop(min, d, with_left(t, x), r),
    decreases larger(height(x), tail_height(t)), 5int,
{
    hide(is_tail);
    lemma_with_left(t, x, r);
    match t {
        Expr::IsNull(_, n) => {
            lemma_is_complete(d, n, r);
        },
        Expr::NotLike(_, y) => {
            lemma_not_like_complete(d, *y, r);
        },
        Expr::In(_, n, y) => {
            lemma_in_complete(d, n, *y, r);
        },
        Expr::Between(_, n, a, b) => {
            lemma_between_complete(d, n, *a, *b, r);
        },
        _ => {},
    }
    lemma_c_tail(min, d, t, x, r);
    lemma_tail_starts(t, r);
    lemma_e_complete(min, d, x, y_tail(t) + r);
}

proof fn lemma_is_complete(d: nat, n: bool, r: Seq<STok>)
    requires
        d > 0,
    ensures
        ({
            let t = Expr::IsNull(no_left(), n);
            p_tail(d, y_tail(t) + r) == Some((t, r))
        }),
{
    let y = y_tail(Expr::IsNull(no_left(), n));
    let s = y + r;
    assert(s.skip(1)[0] == s[1]);
    if n {
        assert(s.skip(2)[0] == s[2]);
    }
    assert(s.skip(y.len() as int) =~= r);
    u_is(d, s);
}

/// Parsing the text of `e` and going on is the same as going on from `e`.
proof fn lemma_e_complete(min: int, d: nat, e: SExpr, r: Seq<STok>)
    requires
        LOW <= min <= level(e),
        prec_ok(e),
        height(e) <= d,
        hp(r) <= level(e),
        !glue(r),
    ensures
        p_e(min, d, y_expr(e) + r) == p_loop(min, d, e, r),
    decreases height(e), 2int,
{
    hide(is_tail);
    lemma_hp(r);
    let c = (d - 1) as nat;
    let close = k(K::RParen) + r;
    assert(hp(close) == NONE) by {
        reveal(is_tail);
    }
    match e {
        Expr::Paren(x) => {
            lemma_e_whole(1, c, *x, close);
            lemma_c_wrap(min, d, Wrap::Paren, *x, r);
        },
        Expr::Agg(f, x) => {
            lemma_e_whole(1, c, *x, close);
            lemma_c_wrap(min, d, Wrap::Agg(f), *x, r);
        },
        Expr::Call(f, x) => {
            lemma_e_whole(0, c, *x, close);
            lemma_c_wrap(min, d, Wrap::Call(f), *x, r);
        },
        Expr::Case(b, x) => {
            let u = k(K::End) + r;
            assert(hp(u) == NONE) by {
                reveal(is_tail);
            }
            lemma_e_whole(LOW as int, c, *x, u);
            lemma_c_wrap(min, d, Wrap::Case(b), *x, r);
        },
        Expr::Not(x) => {
            lemma_e_whole(3, c, *x, r);
            lemma_c_wrap(min, d, Wrap::Not, *x, r);
        },
        Expr::Neg(x) => {
            lemma_e_whole(7, c, *x, r);
            lemma_c_wrap(min, d, Wrap::Neg, *x, r);
        },
        Expr::Bin(o, a, b) => {
            lemma_e_whole(prec(o) + 1, c, *b, r);
            lemma_c_bin(min, d, o, *a, *b, r);
            lemma_e_complete(min, d, *a, k(op_tok(o)) + (y_expr(*b) + r));
        },
        Expr::IsNull(x, n) => {
            lemma_c_left(min, d, Expr::IsNull(no_left(), n), *x, r);
        },
        Expr::NotLike(x, y) => {
            lemma_c_left(min, d, Expr::NotLike(no_left(), y), *x, r);
        },
        Expr::In(x, n, y) => {
            lemma_c_left(min, d, Expr::In(no_left(), n, y), *x, r);
        },
        Expr::Between(x, n, a, b) => {
            lemma_c_left(min, d, Expr::Between(no_left(), n, a, b), *x, r);
        },
        _ => {
            lemma_c_atom(min, d, e, r);
        },
    }
}

// ---- code ----

fn tok_op_exec(t: &Token) -> (r: Option<BinOp>)
    ensures
        r == tok_op(t@),
{
    match t {
        Tok::K(K::Or) => Some(BinOp::Or),
        Tok::K(K::And) => Some(BinOp::And),
        Tok::K(K::Eq) => Some(BinOp::Eq),
        Tok::K(K::Ne) => Some(BinOp::Ne),
        Tok::K(K::Lt) => Some(BinOp::Lt),
        Tok::K(K::Le) => Some(BinOp::Le),
        Tok::K(K::Gt) => Some(BinOp::Gt),
        Tok::K(K::Ge) => Some(BinOp::Ge),
        Tok::K(K::Plus) => Some(BinOp::Add),
        Tok::K(K::Minus) => Some(BinOp::Sub),
        Tok::K(K::Bars) => Some(BinOp::Cat),
        Tok::K(K::As) => Some(BinOp::As),
        Tok::K(K::Star) => Some(BinOp::Mul),
        Tok::K(K::Slash) => Some(BinOp::Div),
        Tok::K(K::Percent) => Some(BinOp::Rem),
        Tok::K(K::Like) => Some(BinOp::Like),
        Tok::K(K::Comma) => Some(BinOp::Comma),
        Tok::K(K::Then) => Some(BinOp::Then),
        Tok::K(K::When) => Some(BinOp::When),
        Tok::K(K::Else) => Some(BinOp::Else),
        _ => None,
    }
}

fn tok_agg_exec(t: &Token) -> (r: Option<AggFn>)
    ensures
        r == tok_agg(t@),
{
    match t {
        Tok::K(K::Count) => Some(AggFn::Count),
        Tok::K(K::Sum) => Some(AggFn::Sum),
        Tok::K(K::Min) => Some(AggFn::Min),
        Tok::K(K::Max) => Some(AggFn::Max),
        Tok::K(K::Avg) => Some(AggFn::Avg),
        _ => None,
    }
}

fn once_exec(f: AggFn) -> (r: Option<AggFn>)
    ensures
        r == once(f),
{
    match f {
        AggFn::Count => Some(AggFn::CountDistinct),
        AggFn::Sum => Some(AggFn::SumDistinct),
        AggFn::Avg => Some(AggFn::AvgDistinct),
        _ => None,
    }
}

fn prec_exec(o: BinOp) -> (r: i32)
    ensures
        r == prec(o),
{
    match o {
        BinOp::Else => -3,
        BinOp::When => -2,
        BinOp::Then => -1,
        BinOp::Comma | BinOp::As => 0,
        BinOp::Or => 1,
        BinOp::And => 2,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Like => 4,
        BinOp::Add | BinOp::Sub | BinOp::Cat => 5,
        BinOp::Mul | BinOp::Div | BinOp::Rem => 6,
    }
}

fn hp_exec(t: &Vec<Token>, i: usize) -> (r: i32)
    requires
        i <= t@.len(),
    ensures
        r == hp(rest(t@, i as int)),
{
    broadcast use group_rest;

    if i >= t.len() {
        return NONE;
    }
    assert(rest(t@, i as int)[0] == t@[i as int]@);
    match tok_op_exec(&t[i]) {
        Some(o) => prec_exec(o),
        None => if at(t, i, K::Is) || at(t, i, K::In) || at(t, i, K::Between) {
            4
        } else if at(t, i, K::Not) && (at(t, i + 1, K::Like) || at(t, i + 1, K::In) || at(t, i + 1, K::Between)) {
            4
        } else {
            NONE
        },
    }
}

/// What a parsing function returns: the tree, where it ends, and its height.
type Got = Option<(PExpr, usize, u32)>;

spec fn got(r: Got, t: Seq<Token>, i: int, p: Option<(SExpr, Seq<STok>)>) -> bool {
    match r {
        Some((e, j, h)) => i <= j <= t.len() && h == height(ev(e)) && p == Some((ev(e), rest(t, j as int))),
        None => p is None,
    }
}

/// `parse_e` of the operand of `w`, which starts at `i`, and the token that ends it.
fn parse_in(t: &Vec<Token>, i: usize, d: u32, w: W) -> (r: Got)
    requires
        i <= t@.len(),
        d <= MAX_DEPTH,
    ensures
        got(
            r,
            t@,
            i as int,
            if w is Not || w is Neg {
                wrap(p_e(inner(wv(w)), d as nat, rest(t@, i as int)), wv(w))
            } else {
                closed_by(p_e(inner(wv(w)), d as nat, rest(t@, i as int)), wv(w))
            },
        ),
        r matches Some((_, _, h)) ==> h <= d + 1,
    decreases d, 2int,
{
    broadcast use group_rest;

    let min: i32 = match w {
        W::Paren | W::Agg(_) => 1,
        W::Not => 3,
        W::Neg => 7,
        W::Case(_) => LOW,
        W::Call(_) => 0,
    };
    proof {
        lemma_e_sound(min as int, d as nat, rest(t@, i as int));
    }
    let (e, mut j, h) = match parse_e(t, i, min, d) {
        Some(x) => x,
        None => return None,
    };
    if !matches!(w, W::Not | W::Neg) {
        if !at(t, j, if matches!(w, W::Case(_)) { K::End } else { K::RParen }) {
            return None;
        }
        j = j + 1;
    }
    let b = match w {
        W::Not => Expr::Not(Box::new(e)),
        W::Neg => Expr::Neg(Box::new(e)),
        W::Paren => Expr::Paren(Box::new(e)),
        W::Agg(f) => Expr::Agg(f, Box::new(e)),
        W::Case(s) => Expr::Case(s, Box::new(e)),
        W::Call(f) => Expr::Call(f, Box::new(e)),
    };
    Some((b, j, h + 1))
}

/// `Wrap`, in code.
enum W {
    Paren,
    Not,
    Neg,
    Agg(AggFn),
    Case(bool),
    Call(Vec<u8>),
}

spec fn wv(w: W) -> Wrap {
    match w {
        W::Paren => Wrap::Paren,
        W::Not => Wrap::Not,
        W::Neg => Wrap::Neg,
        W::Agg(f) => Wrap::Agg(f),
        W::Case(s) => Wrap::Case(s),
        W::Call(f) => Wrap::Call(f@),
    }
}

/// `wrap_at`, and the number of tokens before the operand.
fn wrap_at_exec(t: &Vec<Token>, i: usize) -> (r: Option<(W, usize)>)
    requires
        i <= t@.len(),
    ensures
        match r {
            Some((w, n)) => wrap_at(rest(t@, i as int)) == Some(wv(w)) && n == opener(wv(w)).len() && i + n <= t@.len(),
            None => wrap_at(rest(t@, i as int)) is None,
        },
{
    broadcast use group_rest;

    if i >= t.len() {
        return None;
    }
    let ghost s = rest(t@, i as int);
    assert(s[0] == t@[i as int]@);
    if at(t, i, K::LParen) {
        return Some((W::Paren, 1));
    }
    if at(t, i, K::Not) {
        return Some((W::Not, 1));
    }
    if at(t, i, K::Minus) {
        return Some((W::Neg, 1));
    }
    if at(t, i, K::Case) {
        return if at(t, i + 1, K::When) {
            Some((W::Case(false), 2))
        } else {
            Some((W::Case(true), 1))
        };
    }
    if !at(t, i + 1, K::LParen) {
        return None;
    }
    if let Some(f) = tok_agg_exec(&t[i]) {
        return if is_count_star_exec(t, i) {
            None
        } else {
            if at(t, i + 2, K::Distinct) {
                if let Some(g) = once_exec(f) {
                    return Some((W::Agg(g), 3));
                }
            }
            Some((W::Agg(f), 2))
        };
    }
    match &t[i] {
        Tok::Id(f) => Some((W::Call(copy_bytes(f.as_slice())), 2)),
        _ => None,
    }
}

fn parse_e(t: &Vec<Token>, i: usize, min: i32, d: u32) -> (r: Got)
    requires
        i <= t@.len(),
        LOW <= min <= 7,
        d <= MAX_DEPTH,
    ensures
        got(r, t@, i as int, p_e(min as int, d as nat, rest(t@, i as int))),
    decreases d, 1int,
{
    let ghost s0 = rest(t@, i as int);
    if d == 0 {
        proof {
            u_zero(min as int, s0);
        }
        return None;
    }
    proof {
        u_full(min as int, d as nat, s0);
        lemma_pre_sound(min as int, d as nat, s0);
    }
    let (mut e, mut j, mut h) = match parse_pre(t, i, min, d) {
        Some(x) => x,
        None => return None,
    };
    loop
        invariant
            i <= j <= t@.len(),
            LOW <= min <= 7,
            1 <= d <= MAX_DEPTH,
            s0 == rest(t@, i as int),
            h == height(ev(e)),
            h <= d,
            p_e(min as int, d as nat, s0) == p_loop(min as int, d as nat, ev(e), rest(t@, j as int)),
        decreases t@.len() - j,
    {
        let ghost s = rest(t@, j as int);
        if hp_exec(t, j) < min {
            proof {
                u_stop(min as int, d as nat, ev(e), s);
            }
            return Some((e, j, h));
        }
        if h >= d {
            proof {
                if tok_op(s[0]) is Some {
                    u_op(min as int, d as nat, ev(e), s, tok_op(s[0])->0);
                } else {
                    u_tail(min as int, d as nat, ev(e), s);
                }
            }
            return None;
        }
        assert(j < t@.len() && s[0] == t@[j as int]@);
        match tok_op_exec(&t[j]) {
            Some(o) => {
                proof {
                    u_op(min as int, d as nat, ev(e), s, o);
                }
                if chained_exec(o, &e) {
                    return None;
                }
                match parse_rhs(t, j, o, d - 1) {
                    None => return None,
                    Some((x, q, g)) => {
                        e = Expr::Bin(o, Box::new(e), Box::new(x));
                        h = if h >= g { h + 1 } else { g + 1 };
                        j = q;
                    },
                }
            },
            None => {
                proof {
                    u_tail(min as int, d as nat, ev(e), s);
                    lemma_tail_sound(d as nat, s);
                }
                match parse_tail(t, j, d) {
                    None => return None,
                    Some((x, q, g)) => {
                        if hp_exec(t, q) > 4 {
                            return None;
                        }
                        proof {
                            lemma_with_left(ev(x), ev(e), Seq::empty());
                        }
                        e = with_left_exec(x, e);
                        h = if h >= g { h + 1 } else { g + 1 };
                        j = q;
                    },
                }
            },
        }
    }
}

fn chained_exec(o: BinOp, l: &PExpr) -> (r: bool)
    ensures
        r == chained(o, ev(*l)),
{
    prec_exec(o) == 4 && match l {
        Expr::Bin(p, _, _) => prec_exec(*p) == 4,
        Expr::IsNull(_, _) | Expr::NotLike(_, _) | Expr::In(_, _, _) | Expr::Between(_, _, _, _) => true,
        _ => false,
    }
}

fn with_left_exec(t: PExpr, e: PExpr) -> (r: PExpr)
    requires
        tail_ok(ev(t)),
    ensures
        ev(r) == with_left(ev(t), ev(e)),
{
    match t {
        Expr::IsNull(_, n) => Expr::IsNull(Box::new(e), n),
        Expr::NotLike(_, r) => Expr::NotLike(Box::new(e), r),
        Expr::In(_, n, l) => Expr::In(Box::new(e), n, l),
        Expr::Between(_, n, a, b) => Expr::Between(Box::new(e), n, a, b),
        x => x,
    }
}

/// The comparison at `j` without its left operand, with `tail_height`.
#[verifier::spinoff_prover]
fn parse_tail(t: &Vec<Token>, j: usize, d: u32) -> (r: Got)
    requires
        j < t@.len(),
        1 <= d <= MAX_DEPTH,
        is_tail(rest(t@, j as int)),
    ensures
        match r {
            Some((e, q, h)) => j < q <= t@.len() && h == tail_height(ev(e)) && h < d && p_tail(d as nat, rest(t@, j as int)) == Some(
                (ev(e), rest(t@, q as int)),
            ),
            None => p_tail(d as nat, rest(t@, j as int)) is None,
        },
    decreases d, 0int, 1nat,
{
    broadcast use group_rest;

    let _n = t.len();
    let ghost s = rest(t@, j as int);
    let ghost c = (d - 1) as nat;
    let none: Box<PExpr> = Box::new(Expr::Null);
    assert(Box::new(ev(*none)) == no_left());
    if at(t, j, K::Is) {
        proof {
            u_is(d as nat, s);
        }
        return if at(t, j + 1, K::Null) {
            Some((Expr::IsNull(none, false), j + 2, 0))
        } else if at(t, j + 1, K::Not) && at(t, j + 2, K::Null) {
            Some((Expr::IsNull(none, true), j + 3, 0))
        } else {
            None
        };
    }
    let not = at(t, j, K::Not);
    let i = if not { j + 1 } else { j };
    assert(rest(t@, i as int) == after_not(s));
    if at(t, i, K::Like) {
        parse_not_like(t, Ghost(j), i, Ghost(not), d)
    } else if at(t, i, K::In) {
        parse_in_list(t, Ghost(j), i, not, d)
    } else {
        parse_between(t, Ghost(j), i, not, d)
    }
}

#[verifier::spinoff_prover]
fn parse_not_like(t: &Vec<Token>, Ghost(j): Ghost<usize>, i: usize, Ghost(not): Ghost<bool>, d: u32) -> (r: Got)
    requires
        j <= i < t@.len(),
        1 <= d <= MAX_DEPTH,
        not == starts(rest(t@, j as int), K::Not),
        rest(t@, i as int) == after_not(rest(t@, j as int)),
        starts(rest(t@, i as int), K::Like),
        not,
    ensures
        match r {
            Some((e, q, h)) => j < q <= t@.len() && h == tail_height(ev(e)) && h < d && p_tail(d as nat, rest(t@, j as int)) == Some(
                (ev(e), rest(t@, q as int)),
            ),
            None => p_tail(d as nat, rest(t@, j as int)) is None,
        },
    decreases d, 0int, 0nat,
{
    hide(y_expr);
    broadcast use group_rest;

    let _n = t.len();
    let ghost s = rest(t@, j as int);
    let ghost c = (d - 1) as nat;
    let none: Box<PExpr> = Box::new(Expr::Null);
    assert(Box::new(ev(*none)) == no_left());
    let ghost u = rest(t@, i as int);
    assert(u.skip(1) == rest(t@, i + 1));
    proof {
        u_not_like(d as nat, s);
        lemma_e_sound(5, c, u.skip(1));
    }
    match parse_e(t, i + 1, 5, d - 1) {
        Some((x, q, h)) => Some((Expr::NotLike(none, Box::new(x)), q, h)),
        None => None,
    }
}

#[verifier::spinoff_prover]
fn parse_in_list(t: &Vec<Token>, Ghost(j): Ghost<usize>, i: usize, not: bool, d: u32) -> (r: Got)
    requires
        j <= i < t@.len(),
        1 <= d <= MAX_DEPTH,
        not == starts(rest(t@, j as int), K::Not),
        rest(t@, i as int) == after_not(rest(t@, j as int)),
        starts(rest(t@, i as int), K::In),
    ensures
        match r {
            Some((e, q, h)) => j < q <= t@.len() && h == tail_height(ev(e)) && h < d && p_tail(d as nat, rest(t@, j as int)) == Some(
                (ev(e), rest(t@, q as int)),
            ),
            None => p_tail(d as nat, rest(t@, j as int)) is None,
        },
    decreases d, 0int, 0nat,
{
    hide(y_expr);
    broadcast use group_rest;

    let _n = t.len();
    let ghost s = rest(t@, j as int);
    let ghost c = (d - 1) as nat;
    let none: Box<PExpr> = Box::new(Expr::Null);
    assert(Box::new(ev(*none)) == no_left());
    let ghost u = rest(t@, i as int);
    assert(u.skip(1) == rest(t@, i + 1));
    proof {
        u_in(d as nat, s);
    }
    if !at(t, i + 1, K::LParen) {
        return None;
    }
    assert(u.skip(2) == rest(t@, i + 2));
    proof {
        lemma_e_sound(0, c, u.skip(2));
    }
    match parse_e(t, i + 2, 0, d - 1) {
        Some((x, q, h)) => if at(t, q, K::RParen) {
            Some((Expr::In(none, not, Box::new(x)), q + 1, h))
        } else {
            None
        },
        None => None,
    }
}

#[verifier::spinoff_prover]
fn parse_between(t: &Vec<Token>, Ghost(j): Ghost<usize>, i: usize, not: bool, d: u32) -> (r: Got)
    requires
        j <= i < t@.len(),
        1 <= d <= MAX_DEPTH,
        not == starts(rest(t@, j as int), K::Not),
        rest(t@, i as int) == after_not(rest(t@, j as int)),
        starts(rest(t@, i as int), K::Between),
    ensures
        match r {
            Some((e, q, h)) => j < q <= t@.len() && h == tail_height(ev(e)) && h < d && p_tail(d as nat, rest(t@, j as int)) == Some(
                (ev(e), rest(t@, q as int)),
            ),
            None => p_tail(d as nat, rest(t@, j as int)) is None,
        },
    decreases d, 0int, 0nat,
{
    hide(y_expr);
    broadcast use group_rest;

    let _n = t.len();
    let ghost s = rest(t@, j as int);
    let ghost c = (d - 1) as nat;
    let none: Box<PExpr> = Box::new(Expr::Null);
    assert(Box::new(ev(*none)) == no_left());
    let ghost u = rest(t@, i as int);
    assert(u.skip(1) == rest(t@, i + 1));
    proof {
        u_between(d as nat, s);
        lemma_e_sound(5, c, u.skip(1));
    }
    match parse_e(t, i + 1, 5, d - 1) {
        Some((a, q, g)) => {
            if !at(t, q, K::And) {
                return None;
            }
            proof {
                lemma_e_sound(5, c, rest(t@, q + 1));
            }
            match parse_e(t, q + 1, 5, d - 1) {
                Some((b, v, h)) => Some((Expr::Between(none, not, Box::new(a), Box::new(b)), v, if g >= h { g } else { h })),
                None => None,
            }
        },
        None => None,
    }
}

/// The right operand of the operator at `j`.
fn parse_rhs(t: &Vec<Token>, j: usize, o: BinOp, d: u32) -> (r: Got)
    requires
        j < t@.len(),
        d <= MAX_DEPTH,
    ensures
        got(r, t@, j + 1, p_e(prec(o) + 1, d as nat, rest(t@, j as int).skip(1))),
        r matches Some((_, q, g)) ==> g <= d && j < q,
    decreases d, 2int,
{
    broadcast use group_rest;

    let _n = t.len();
    proof {
        lemma_e_sound(prec(o) + 1, d as nat, rest(t@, j as int).skip(1));
    }
    parse_e(t, j + 1, prec_exec(o) + 1, d)
}

fn is_count_star_exec(t: &Vec<Token>, i: usize) -> (r: bool)
    requires
        i <= t@.len(),
    ensures
        r == is_count_star(rest(t@, i as int)),
        r ==> i + 4 <= t@.len() <= usize::MAX,
{
    broadcast use group_rest;

    let ghost s = rest(t@, i as int);
    proof {
        if s.len() >= 4 {
            assert(s.skip(1)[0] == s[1] && s.skip(2)[0] == s[2] && s.skip(3)[0] == s[3]);
        }
    }
    at(t, i, K::Count) && at(t, i + 1, K::LParen) && at(t, i + 2, K::Star) && at(t, i + 3, K::RParen)
}

fn parse_atom(t: &Vec<Token>, i: usize) -> (r: Got)
    requires
        i <= t@.len(),
    ensures
        got(r, t@, i as int, atom(rest(t@, i as int))),
        r matches Some((_, _, h)) ==> h == 1,
{
    broadcast use group_rest;

    if i >= t.len() {
        return None;
    }
    let ghost s = rest(t@, i as int);
    assert(s[0] == t@[i as int]@);
    match &t[i] {
        Tok::Num(n) => Some((Expr::Num(*n), i + 1, 1)),
        Tok::Str(x) => Some((Expr::Str(copy_bytes(x.as_slice())), i + 1, 1)),
        Tok::Param(n) => Some((Expr::Param(*n), i + 1, 1)),
        Tok::Sub(u, k) => Some((Expr::Sub(*u, *k), i + 1, 1)),
        Tok::Id(a) => {
            proof {
                if s.len() >= 3 {
                    assert(s[1] == s.skip(1)[0]);
                    assert(s[2] == t@[i + 2]@);
                }
            }
            let x = copy_bytes(a.as_slice());
            if at(t, i + 1, K::Dot) && i + 2 < t.len() {
                if let Tok::Id(b) = &t[i + 2] {
                    return Some((Expr::Col(Some(x), copy_bytes(b.as_slice())), i + 3, 1));
                }
            }
            Some((Expr::Col(None, x), i + 1, 1))
        },
        Tok::K(kw) => match *kw {
            K::Null => Some((Expr::Null, i + 1, 1)),
            K::True => Some((Expr::Bool(true), i + 1, 1)),
            K::False => Some((Expr::Bool(false), i + 1, 1)),
            K::Boolean => Some((Expr::Type(Ty::Bool), i + 1, 1)),
            K::Integer => Some((Expr::Type(Ty::Int), i + 1, 1)),
            K::Text => Some((Expr::Type(Ty::Text), i + 1, 1)),
            _ => if is_count_star_exec(t, i) {
                Some((Expr::CountStar, i + 4, 1))
            } else {
                None
            },
        },
    }
}

fn parse_pre(t: &Vec<Token>, i: usize, min: i32, d: u32) -> (r: Got)
    requires
        i <= t@.len(),
        LOW <= min <= 7,
        1 <= d <= MAX_DEPTH,
    ensures
        got(r, t@, i as int, p_pre(min as int, d as nat, rest(t@, i as int))),
        r matches Some((e, j, h)) ==> h <= d,
    decreases d, 0int,
{
    broadcast use group_rest;

    let ghost s = rest(t@, i as int);
    match wrap_at_exec(t, i) {
        Some((w, n)) => {
            proof {
                u_wrap(min as int, d as nat, s, wv(w));
            }
            if matches!(w, W::Not) && min > 3 {
                return None;
            }
            assert(i + n <= t@.len());
            let _m = t.len();
            assert(s.skip(n as int) == rest(t@, i + n));
            parse_in(t, i + n, d - 1, w)
        },
        None => {
            proof {
                u_atom(min as int, d as nat, s);
            }
            parse_atom(t, i)
        },
    }
}

impl Syn for Expr<Vec<u8>> {
    type V = SExpr;

    open spec fn vw(self) -> SExpr {
        ev(self)
    }

    open spec fn y(v: SExpr) -> Seq<STok> {
        y_expr(v)
    }

    open spec fn wf(v: SExpr) -> bool {
        wf_expr(v)
    }

    closed spec fn p(s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
        p_e(1, MAX_DEPTH as nat, s)
    }

    open spec fn ext(t: STok) -> bool {
        ext_expr(t)
    }

    proof fn sound(s: Seq<STok>) {
        lemma_e_sound(1, MAX_DEPTH as nat, s);
    }

    proof fn complete(v: SExpr, r: Seq<STok>) {
        u_stop(1, MAX_DEPTH as nat, v, r);
        lemma_e_complete(1, MAX_DEPTH as nat, v, r);
    }

    fn parse(t: &Vec<Token>, i: usize) -> (r: Option<(Self, usize)>) {
        match parse_e(t, i, 1, MAX_DEPTH) {
            Some((e, j, _)) => Some((e, j)),
            None => None,
        }
    }
}

impl ListSyn for Expr<Vec<u8>> {
    proof fn list_laws(v: SExpr) {
        lemma_y_len(v);
    }
}

} // verus!
