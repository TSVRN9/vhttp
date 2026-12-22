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
        Tok::K(K::Star) => Some(BinOp::Mul),
        Tok::K(K::Slash) => Some(BinOp::Div),
        Tok::K(K::Percent) => Some(BinOp::Rem),
        _ => None,
    }
}

pub open spec fn tok_agg(t: STok) -> Option<AggFn> {
    match t {
        Tok::K(K::Count) => Some(AggFn::Count),
        Tok::K(K::Sum) => Some(AggFn::Sum),
        Tok::K(K::Min) => Some(AggFn::Min),
        Tok::K(K::Max) => Some(AggFn::Max),
        _ => None,
    }
}

/// The precedence of the operator that `s` starts with, 0 when it starts with none.
spec fn hp(s: Seq<STok>) -> int {
    if s.len() == 0 {
        0
    } else if tok_op(s[0]) is Some {
        prec(tok_op(s[0])->0)
    } else if starts(s, K::Is) {
        4
    } else {
        0
    }
}

pub open spec fn ext_expr(t: STok) -> bool {
    tok_op(t) is Some || t == Tok::<Name>::K(K::Is) || t == Tok::<Name>::K(K::Dot)
}

#[allow(dead_code)]
ghost enum Wrap {
    Paren,
    Not,
    Neg,
    Agg(AggFn),
}

spec fn wrapped(w: Wrap, e: SExpr) -> SExpr {
    match w {
        Wrap::Paren => Expr::Paren(Box::new(e)),
        Wrap::Not => Expr::Not(Box::new(e)),
        Wrap::Neg => Expr::Neg(Box::new(e)),
        Wrap::Agg(f) => Expr::Agg(f, Box::new(e)),
    }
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
        Some((e, t)) => if starts(t, K::RParen) {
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
            Tok::K(K::Null) => Some((Expr::Null, s.skip(1))),
            Tok::K(K::True) => Some((Expr::Bool(true), s.skip(1))),
            Tok::K(K::False) => Some((Expr::Bool(false), s.skip(1))),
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
}

spec fn part_no(q: Part) -> int {
    match q {
        Part::Pre(_) => 0,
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
            } else if starts(s, K::LParen) {
                closed_by(p_x(Part::Full(1), (d - 1) as nat, s.skip(1)), Wrap::Paren)
            } else if starts(s, K::Not) {
                if min <= 3 {
                    wrap(p_x(Part::Full(3), (d - 1) as nat, s.skip(1)), Wrap::Not)
                } else {
                    None
                }
            } else if starts(s, K::Minus) {
                wrap(p_x(Part::Full(7), (d - 1) as nat, s.skip(1)), Wrap::Neg)
            } else if tok_agg(s[0]) is Some && !is_count_star(s) {
                if starts(s.skip(1), K::LParen) {
                    closed_by(p_x(Part::Full(1), (d - 1) as nat, s.skip(2)), Wrap::Agg(tok_agg(s[0])->0))
                } else {
                    None
                }
            } else {
                atom(s)
            }
        },
        Part::Loop(min, e) => {
            if s.len() == 0 {
                Some((e, s))
            } else if tok_op(s[0]) is Some && prec(tok_op(s[0])->0) >= min {
                let o = tok_op(s[0])->0;
                if height(e) >= d {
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
            } else if starts(s, K::Is) && min <= 4 {
                if height(e) >= d {
                    None
                } else if starts(s.skip(1), K::Null) && hp(s.skip(2)) <= 4 {
                    p_x(Part::Loop(min, Expr::IsNull(Box::new(e), false)), d, s.skip(2))
                } else if starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) && hp(s.skip(3)) <= 4 {
                    p_x(Part::Loop(min, Expr::IsNull(Box::new(e), true)), d, s.skip(3))
                } else {
                    None
                }
            } else {
                Some((e, s))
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

proof fn u_paren(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::LParen),
    ensures
        p_pre(min, d, s) == closed_by(p_e(1, (d - 1) as nat, s.skip(1)), Wrap::Paren),
{
    reveal(p_x);
}

proof fn u_not(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::Not),
    ensures
        p_pre(min, d, s) == if min <= 3 {
            wrap(p_e(3, (d - 1) as nat, s.skip(1)), Wrap::Not)
        } else {
            None
        },
{
    reveal(p_x);
}

proof fn u_neg(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        starts(s, K::Minus),
    ensures
        p_pre(min, d, s) == wrap(p_e(7, (d - 1) as nat, s.skip(1)), Wrap::Neg),
{
    reveal(p_x);
}

proof fn u_agg(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        s.len() > 0,
        tok_agg(s[0]) is Some,
        !is_count_star(s),
    ensures
        p_pre(min, d, s) == if starts(s.skip(1), K::LParen) {
            closed_by(p_e(1, (d - 1) as nat, s.skip(2)), Wrap::Agg(tok_agg(s[0])->0))
        } else {
            None
        },
{
    reveal(p_x);
}

spec fn is_atom_start(s: Seq<STok>) -> bool {
    !starts(s, K::LParen) && !starts(s, K::Not) && !starts(s, K::Minus) && (s.len() > 0 && tok_agg(s[0]) is Some ==> is_count_star(s))
}

proof fn u_atom(min: int, d: nat, s: Seq<STok>)
    requires
        d > 0,
        is_atom_start(s),
    ensures
        p_pre(min, d, s) == atom(s),
{
    reveal(p_x);
}

/// `p_loop` when an operator follows.
spec fn b_op(min: int, d: nat, e: SExpr, s: Seq<STok>, o: BinOp) -> Option<(SExpr, Seq<STok>)> {
    if height(e) >= d {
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

/// `p_loop` when IS follows.
spec fn b_is(min: int, d: nat, e: SExpr, s: Seq<STok>) -> Option<(SExpr, Seq<STok>)> {
    if height(e) >= d {
        None
    } else if starts(s.skip(1), K::Null) && hp(s.skip(2)) <= 4 {
        p_loop(min, d, Expr::IsNull(Box::new(e), false), s.skip(2))
    } else if starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) && hp(s.skip(3)) <= 4 {
        p_loop(min, d, Expr::IsNull(Box::new(e), true), s.skip(3))
    } else {
        None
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

proof fn u_is(min: int, d: nat, e: SExpr, s: Seq<STok>)
    requires
        starts(s, K::Is),
        min <= 4,
    ensures
        p_loop(min, d, e, s) == b_is(min, d, e, s),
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
        1 <= min <= 7,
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
        1 <= min <= 7,
        d > 0,
    ensures
        atom(s) matches Some((e, r)) ==> good(min, d, s, e, r) && hp(r) <= level(e),
{
    if let Some((e, r)) = atom(s) {
        lemma_hp(r);
        assert(s =~= y_expr(e) + r);
    }
}

/// `n` tokens and then `x`, and `)` after it unless `w` is a prefix operator.
proof fn lemma_wrap_sound(d: nat, s: Seq<STok>, n: int, w: Wrap, x: SExpr, u: Seq<STok>, r: Seq<STok>)
    requires
        0 < n <= s.len(),
        s.skip(n) == y_expr(x) + u,
        match w {
            Wrap::Not | Wrap::Neg => r == u,
            _ => starts(u, K::RParen) && r == u.skip(1),
        },
        match w {
            Wrap::Paren => n == 1 && starts(s, K::LParen),
            Wrap::Not => n == 1 && starts(s, K::Not),
            Wrap::Neg => n == 1 && starts(s, K::Minus),
            Wrap::Agg(f) => n == 2 && s[0] == Tok::<Name>::K(agg_tok(f)) && s[1] == Tok::<Name>::K(K::LParen),
        },
    ensures
        s == y_expr(wrapped(w, x)) + r,
{
    assert(s =~= s.take(n) + s.skip(n));
    match w {
        Wrap::Not | Wrap::Neg => {},
        _ => {
            lemma_uncons(u);
        },
    }
    if n == 1 {
        assert(s.take(n) =~= seq![s[0]]);
    } else {
        assert(s.take(n) =~= seq![s[0], s[1]]);
    }
    assert(s =~= y_expr(wrapped(w, x)) + r);
}

proof fn lemma_pre_sound(min: int, d: nat, s: Seq<STok>)
    requires
        1 <= min <= 7,
        d > 0,
    ensures
        p_pre(min, d, s) matches Some((e, r)) ==> good(min, d, s, e, r) && hp(r) <= level(e),
    decreases d, 0int, s.len(),
{
    let c = (d - 1) as nat;
    if let Some((e, r)) = p_pre(min, d, s) {
        lemma_hp(r);
    }
    if starts(s, K::LParen) {
        u_paren(min, d, s);
        lemma_e_sound(1, c, s.skip(1));
        if let Some((x, u)) = p_e(1, c, s.skip(1)) {
            if starts(u, K::RParen) {
                lemma_wrap_sound(d, s, 1, Wrap::Paren, x, u, u.skip(1));
            }
        }
    } else if starts(s, K::Not) {
        u_not(min, d, s);
        lemma_e_sound(3, c, s.skip(1));
        if let Some((x, u)) = p_e(3, c, s.skip(1)) {
            lemma_wrap_sound(d, s, 1, Wrap::Not, x, u, u);
        }
    } else if starts(s, K::Minus) {
        u_neg(min, d, s);
        lemma_e_sound(7, c, s.skip(1));
        if let Some((x, u)) = p_e(7, c, s.skip(1)) {
            lemma_wrap_sound(d, s, 1, Wrap::Neg, x, u, u);
        }
    } else if s.len() > 0 && tok_agg(s[0]) is Some && !is_count_star(s) {
        let f = tok_agg(s[0])->0;
        u_agg(min, d, s);
        lemma_e_sound(1, c, s.skip(2));
        if starts(s.skip(1), K::LParen) {
            assert(s[1] == s.skip(1)[0]);
            if let Some((x, u)) = p_e(1, c, s.skip(2)) {
                if starts(u, K::RParen) {
                    lemma_wrap_sound(d, s, 2, Wrap::Agg(f), x, u, u.skip(1));
                }
            }
        }
    } else {
        u_atom(min, d, s);
        lemma_atom_sound(min, d, s);
    }
}

proof fn lemma_hp(s: Seq<STok>)
    ensures
        0 <= hp(s) <= 6,
        hp(s) != 3,
{
}

proof fn lemma_loop_sound(min: int, d: nat, e: SExpr, s: Seq<STok>)
    requires
        1 <= min <= 7,
        prec_ok(e),
        height(e) <= d,
        level(e) >= min,
        hp(s) <= level(e),
    ensures
        p_loop(min, d, e, s) matches Some((x, r)) ==> good(min, d, y_expr(e) + s, x, r) && hp(r) < min,
    decreases d, 1int, s.len(),
{
    if hp(s) < min {
        u_stop(min, d, e, s);
    } else if let Some(o) = tok_op(s[0]) {
        u_op(min, d, e, s, o);
        if height(e) < d {
            lemma_e_sound(prec(o) + 1, (d - 1) as nat, s.skip(1));
            if let Some((x, r)) = p_e(prec(o) + 1, (d - 1) as nat, s.skip(1)) {
                if r.len() < s.len() {
                    let b = Expr::Bin(o, Box::new(e), Box::new(x));
                    lemma_uncons(s);
                    assert(s[0] == Tok::<Name>::K(op_tok(o)));
                    lemma_loop_sound(min, d, b, r);
                    assert(y_expr(e) + s =~= y_expr(b) + r);
                }
            }
        }
    } else {
        u_is(min, d, e, s);
        if height(e) < d {
            if starts(s.skip(1), K::Null) && hp(s.skip(2)) <= 4 {
                assert(s[1] == s.skip(1)[0]);
                lemma_is_text(e, false, s, s.skip(2));
                lemma_loop_sound(min, d, Expr::IsNull(Box::new(e), false), s.skip(2));
            } else if starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) && hp(s.skip(3)) <= 4 {
                assert(s[1] == s.skip(1)[0]);
                assert(s[2] == s.skip(2)[0]);
                lemma_is_text(e, true, s, s.skip(3));
                lemma_loop_sound(min, d, Expr::IsNull(Box::new(e), true), s.skip(3));
            }
        }
    }
}

spec fn is_toks(n: bool) -> Seq<STok> {
    if n {
        seq![Tok::K(K::Is), Tok::K(K::Not), Tok::K(K::Null)]
    } else {
        seq![Tok::K(K::Is), Tok::K(K::Null)]
    }
}

proof fn lemma_is_text(e: SExpr, n: bool, s: Seq<STok>, r: Seq<STok>)
    requires
        s.len() >= is_toks(n).len(),
        r == s.skip(is_toks(n).len() as int),
        forall|i: int| 0 <= i < is_toks(n).len() ==> s[i] == is_toks(n)[i],
    ensures
        y_expr(e) + s == y_expr(Expr::IsNull(Box::new(e), n)) + r,
{
    assert(s =~= is_toks(n) + r);
    assert(y_expr(e) + s =~= y_expr(Expr::IsNull(Box::new(e), n)) + r);
}

// ---- completeness ----

proof fn lemma_y_len(e: SExpr)
    ensures
        y_expr(e).len() > 0,
        y_expr(e)[0] != Tok::<Name>::K(K::Primary),
        y_expr(e)[0] != Tok::<Name>::K(K::Unique),
        y_expr(e)[0] != Tok::<Name>::K(K::Star),
    decreases e,
{
    match e {
        Expr::IsNull(x, _) => lemma_y_len(*x),
        Expr::Bin(_, l, _) => lemma_y_len(*l),
        _ => {},
    }
}

/// What the start of a tree with one enclosed operand parses to, given how the operand parses.
proof fn lemma_c_wrap(min: int, d: nat, w: Wrap, x: SExpr, r: Seq<STok>)
    requires
        d > 0,
        w is Not ==> min <= 3,
        match w {
            Wrap::Not => p_e(3, (d - 1) as nat, y_expr(x) + r) == Some((x, r)),
            Wrap::Neg => p_e(7, (d - 1) as nat, y_expr(x) + r) == Some((x, r)),
            _ => p_e(1, (d - 1) as nat, y_expr(x) + (k(K::RParen) + r)) == Some((x, k(K::RParen) + r)),
        },
    ensures
        p_e(min, d, y_expr(wrapped(w, x)) + r) == p_loop(min, d, wrapped(w, x), r),
{
    let s = y_expr(wrapped(w, x)) + r;
    let u = k(K::RParen) + r;
    assert(u.skip(1) =~= r);
    u_full(min, d, s);
    match w {
        Wrap::Paren => {
            assert(s.skip(1) =~= y_expr(x) + u);
            u_paren(min, d, s);
        },
        Wrap::Not => {
            assert(s.skip(1) =~= y_expr(x) + r);
            u_not(min, d, s);
        },
        Wrap::Neg => {
            assert(s.skip(1) =~= y_expr(x) + r);
            u_neg(min, d, s);
        },
        Wrap::Agg(f) => {
            assert(s.skip(1)[0] == s[1]);
            assert(s.skip(2) =~= y_expr(x) + u);
            lemma_y_len(x);
            assert(s[2] == y_expr(x)[0]);
            assert(s[0] == Tok::<Name>::K(agg_tok(f)));
            u_agg(min, d, s);
        },
    }
}

proof fn lemma_c_atom(min: int, d: nat, e: SExpr, r: Seq<STok>)
    requires
        d > 0,
        !starts(r, K::Dot),
        e is Num || e is Str || e is Null || e is Bool || e is Param || e is Col || e is CountStar,
    ensures
        p_e(min, d, y_expr(e) + r) == p_loop(min, d, e, r),
{
    let s = y_expr(e) + r;
    assert(s[0] == y_expr(e)[0]);
    u_full(min, d, s);
    u_atom(min, d, s);
    match e {
        Expr::Col(Some(t), a) => {
            assert(s.skip(3) =~= r);
        },
        Expr::CountStar => {
            assert(s.skip(4) =~= r);
        },
        _ => {
            assert(s.skip(1) =~= r);
            if s.len() >= 3 {
                assert(s[1] == r[0]);
            }
        },
    }
}

proof fn lemma_c_is(min: int, d: nat, x: SExpr, n: bool, r: Seq<STok>)
    requires
        height(x) < d,
        min <= 4,
        hp(r) <= 4,
    ensures
        p_loop(min, d, x, is_toks(n) + r) == p_loop(min, d, Expr::IsNull(Box::new(x), n), r),
        y_expr(Expr::IsNull(Box::new(x), n)) + r == y_expr(x) + (is_toks(n) + r),
        hp(is_toks(n) + r) == 4,
        !starts(is_toks(n) + r, K::Dot),
{
    let t = is_toks(n);
    let u = t + r;
    assert(u.skip(t.len() as int) =~= r);
    lemma_is_text(x, n, u, r);
    assert(u[0] == t[0]);
    assert(u.skip(1)[0] == t[1]);
    if n {
        assert(u.skip(2)[0] == t[2]);
    }
    u_is(min, d, x, u);
}

proof fn lemma_c_bin(min: int, d: nat, o: BinOp, a: SExpr, b: SExpr, r: Seq<STok>)
    requires
        height(a) < d,
        min <= prec(o),
        p_e(prec(o) + 1, (d - 1) as nat, y_expr(b) + r) == Some((b, r)),
    ensures
        ({
            let e = Expr::Bin(o, Box::new(a), Box::new(b));
            let u = k(op_tok(o)) + (y_expr(b) + r);
            &&& p_loop(min, d, a, u) == p_loop(min, d, e, r)
            &&& y_expr(e) + r == y_expr(a) + u
            &&& hp(u) == prec(o) && !starts(u, K::Dot)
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

/// No expression starts with `*`, so `SELECT *` is not a list.
pub proof fn lemma_star(e: SExpr)
    ensures
        y_expr(e).len() > 0,
        y_expr(e)[0] != Tok::<Name>::K(K::Star),
{
    lemma_y_len(e);
}

/// Parsing the text of `e` and going on is the same as going on from `e`.
proof fn lemma_e_complete(min: int, d: nat, e: SExpr, r: Seq<STok>)
    requires
        1 <= min <= level(e),
        prec_ok(e),
        height(e) <= d,
        hp(r) <= level(e),
        !starts(r, K::Dot),
    ensures
        p_e(min, d, y_expr(e) + r) == p_loop(min, d, e, r),
    decreases e,
{
    lemma_hp(r);
    match e {
        Expr::Paren(x) => {
            let u = k(K::RParen) + r;
            assert(hp(u) == 0);
            lemma_e_complete(1, (d - 1) as nat, *x, u);
            u_stop(1, (d - 1) as nat, *x, u);
            lemma_c_wrap(min, d, Wrap::Paren, *x, r);
        },
        Expr::Agg(f, x) => {
            let u = k(K::RParen) + r;
            assert(hp(u) == 0);
            lemma_e_complete(1, (d - 1) as nat, *x, u);
            u_stop(1, (d - 1) as nat, *x, u);
            lemma_c_wrap(min, d, Wrap::Agg(f), *x, r);
        },
        Expr::Not(x) => {
            lemma_e_complete(3, (d - 1) as nat, *x, r);
            u_stop(3, (d - 1) as nat, *x, r);
            lemma_c_wrap(min, d, Wrap::Not, *x, r);
        },
        Expr::Neg(x) => {
            lemma_e_complete(7, (d - 1) as nat, *x, r);
            u_stop(7, (d - 1) as nat, *x, r);
            lemma_c_wrap(min, d, Wrap::Neg, *x, r);
        },
        Expr::IsNull(x, n) => {
            lemma_c_is(min, d, *x, n, r);
            lemma_e_complete(min, d, *x, is_toks(n) + r);
        },
        Expr::Bin(o, a, b) => {
            lemma_e_complete(prec(o) + 1, (d - 1) as nat, *b, r);
            u_stop(prec(o) + 1, (d - 1) as nat, *b, r);
            lemma_c_bin(min, d, o, *a, *b, r);
            lemma_e_complete(min, d, *a, k(op_tok(o)) + (y_expr(*b) + r));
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
        Tok::K(K::Star) => Some(BinOp::Mul),
        Tok::K(K::Slash) => Some(BinOp::Div),
        Tok::K(K::Percent) => Some(BinOp::Rem),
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
        _ => None,
    }
}

fn prec_exec(o: BinOp) -> (r: u32)
    ensures
        r == prec(o),
{
    match o {
        BinOp::Or => 1,
        BinOp::And => 2,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 4,
        BinOp::Add | BinOp::Sub => 5,
        BinOp::Mul | BinOp::Div | BinOp::Rem => 6,
    }
}

fn hp_exec(t: &Vec<Token>, i: usize) -> (r: u32)
    requires
        i <= t@.len(),
    ensures
        r == hp(rest(t@, i as int)),
{
    broadcast use group_rest;

    if i >= t.len() {
        return 0;
    }
    assert(rest(t@, i as int)[0] == t@[i as int]@);
    match tok_op_exec(&t[i]) {
        Some(o) => prec_exec(o),
        None => if at(t, i, K::Is) {
            4
        } else {
            0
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

/// `parse_e` of an operand of `w`, which starts `n` tokens in, and the `)` that ends all but the prefix operators.
fn parse_in(t: &Vec<Token>, i: usize, min: u32, d: u32, w: W) -> (r: Got)
    requires
        i <= t@.len(),
        1 <= min <= 7,
        d <= MAX_DEPTH,
    ensures
        got(
            r,
            t@,
            i as int,
            if w is Not || w is Neg {
                wrap(p_e(min as int, d as nat, rest(t@, i as int)), wv(w))
            } else {
                closed_by(p_e(min as int, d as nat, rest(t@, i as int)), wv(w))
            },
        ),
        r matches Some((_, _, h)) ==> h <= d + 1,
    decreases d, 2int,
{
    broadcast use group_rest;

    proof {
        lemma_e_sound(min as int, d as nat, rest(t@, i as int));
    }
    let (e, mut j, h) = match parse_e(t, i, min, d) {
        Some(x) => x,
        None => return None,
    };
    let b = match w {
        W::Not => Expr::Not(Box::new(e)),
        W::Neg => Expr::Neg(Box::new(e)),
        W::Paren | W::Agg(_) => {
            if !at(t, j, K::RParen) {
                return None;
            }
            j = j + 1;
            match w {
                W::Agg(f) => Expr::Agg(f, Box::new(e)),
                _ => Expr::Paren(Box::new(e)),
            }
        },
    };
    Some((b, j, h + 1))
}

/// `Wrap`, in code.
enum W {
    Paren,
    Not,
    Neg,
    Agg(AggFn),
}

spec fn wv(w: W) -> Wrap {
    match w {
        W::Paren => Wrap::Paren,
        W::Not => Wrap::Not,
        W::Neg => Wrap::Neg,
        W::Agg(f) => Wrap::Agg(f),
    }
}

fn parse_e(t: &Vec<Token>, i: usize, min: u32, d: u32) -> (r: Got)
    requires
        i <= t@.len(),
        1 <= min <= 7,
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
            1 <= min <= 7,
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
                    u_is(min as int, d as nat, ev(e), s);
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
                    u_is(min as int, d as nat, ev(e), s);
                }
                match parse_is(t, j) {
                    None => return None,
                    Some((n, q)) => {
                        e = Expr::IsNull(Box::new(e), n);
                        h = h + 1;
                        j = q;
                    },
                }
            },
        }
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

/// What follows the IS at `j`: whether there is a NOT, and where the NULL ends.
fn parse_is(t: &Vec<Token>, j: usize) -> (r: Option<(bool, usize)>)
    requires
        starts(rest(t@, j as int), K::Is),
        j < t@.len(),
    ensures
        ({
            let s = rest(t@, j as int);
            match r {
                Some((false, q)) => j < q <= t@.len() && starts(s.skip(1), K::Null) && hp(s.skip(2)) <= 4 && rest(t@, q as int)
                    == s.skip(2),
                Some((true, q)) => j < q <= t@.len() && starts(s.skip(1), K::Not) && starts(s.skip(2), K::Null) && hp(s.skip(3))
                    <= 4 && rest(t@, q as int) == s.skip(3),
                None => !(starts(s.skip(1), K::Null) && hp(s.skip(2)) <= 4) && !(starts(s.skip(1), K::Not) && starts(
                    s.skip(2),
                    K::Null,
                ) && hp(s.skip(3)) <= 4),
            }
        }),
{
    broadcast use group_rest;

    let _n = t.len();
    let ghost s = rest(t@, j as int);
    assert(s.skip(1) == rest(t@, j + 1));
    if at(t, j + 1, K::Null) {
        assert(s.skip(2) == rest(t@, j + 2));
        if hp_exec(t, j + 2) <= 4 {
            return Some((false, j + 2));
        }
    } else if at(t, j + 1, K::Not) {
        assert(s.skip(2) == rest(t@, j + 2));
        if at(t, j + 2, K::Null) {
            assert(s.skip(3) == rest(t@, j + 3));
            if hp_exec(t, j + 3) <= 4 {
                return Some((true, j + 3));
            }
        }
    }
    None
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
            _ => if is_count_star_exec(t, i) {
                Some((Expr::CountStar, i + 4, 1))
            } else {
                None
            },
        },
    }
}

fn parse_pre(t: &Vec<Token>, i: usize, min: u32, d: u32) -> (r: Got)
    requires
        i <= t@.len(),
        1 <= min <= 7,
        1 <= d <= MAX_DEPTH,
    ensures
        got(r, t@, i as int, p_pre(min as int, d as nat, rest(t@, i as int))),
        r matches Some((e, j, h)) ==> h <= d,
    decreases d, 0int,
{
    broadcast use group_rest;

    let ghost s = rest(t@, i as int);
    let ghost m = min as int;
    let ghost n = d as nat;
    if at(t, i, K::LParen) {
        proof {
            u_paren(m, n, s);
        }
        return parse_in(t, i + 1, 1, d - 1, W::Paren);
    }
    if at(t, i, K::Not) {
        proof {
            u_not(m, n, s);
        }
        return if min <= 3 {
            parse_in(t, i + 1, 3, d - 1, W::Not)
        } else {
            None
        };
    }
    if at(t, i, K::Minus) {
        proof {
            u_neg(m, n, s);
        }
        return parse_in(t, i + 1, 7, d - 1, W::Neg);
    }
    if i < t.len() && !is_count_star_exec(t, i) {
        assert(s[0] == t@[i as int]@);
        if let Some(f) = tok_agg_exec(&t[i]) {
            proof {
                u_agg(m, n, s);
            }
            return if at(t, i + 1, K::LParen) {
                parse_in(t, i + 2, 1, d - 1, W::Agg(f))
            } else {
                None
            };
        }
    }
    proof {
        u_atom(m, n, s);
    }
    parse_atom(t, i)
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
