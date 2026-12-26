//! The grammar: `y_*` gives the tokens of a tree and `wf_*` says which trees are in the language, so a token sequence `s`
//! means the statement `t` when `wf_stmt(t) && s == y_stmt(t)`. `parse` is proved to find the only such tree, or that there
//! is none. Lexical rules are in `lex`.
#[cfg(verus_only)]
use crate::ast::*;
use vstd::prelude::*;

verus! {

/// The largest height of an expression tree (SQLite's SQLITE_MAX_EXPR_DEPTH): bounds the recursion of the parser, the
/// binder and the evaluator.
pub const MAX_DEPTH: u32 = 200;

pub open spec fn k(x: K) -> Seq<STok> {
    seq![Tok::K(x)]
}

pub open spec fn op_tok(o: BinOp) -> K {
    match o {
        BinOp::Or => K::Or,
        BinOp::And => K::And,
        BinOp::Eq => K::Eq,
        BinOp::Ne => K::Ne,
        BinOp::Lt => K::Lt,
        BinOp::Le => K::Le,
        BinOp::Gt => K::Gt,
        BinOp::Ge => K::Ge,
        BinOp::Add => K::Plus,
        BinOp::Sub => K::Minus,
        BinOp::Cat => K::Bars,
        BinOp::As => K::As,
        BinOp::Mul => K::Star,
        BinOp::Div => K::Slash,
        BinOp::Rem => K::Percent,
        BinOp::Like => K::Like,
        BinOp::Comma => K::Comma,
        BinOp::Then => K::Then,
        BinOp::When => K::When,
        BinOp::Else => K::Else,
    }
}

/// Precedence, loosest first: OR, AND, NOT, comparison (LIKE, IN, BETWEEN and IS as well), + - and `||`, * / %, unary minus. Below 1 are
/// those that are no operators of an expression: the comma of a list and the AS of a CAST, and THEN, WHEN and ELSE.
pub open spec fn prec(o: BinOp) -> int {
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

pub open spec fn level(e: SExpr) -> int {
    match e {
        Expr::Bin(o, _, _) => prec(o),
        Expr::Not(_) => 3,
        Expr::IsNull(_, _) | Expr::NotLike(_, _) | Expr::In(_, _, _) | Expr::Between(_, _, _, _) => 4,
        Expr::Neg(_) => 7,
        _ => 8,
    }
}

/// Whether an aggregate takes each value once.
pub open spec fn of_distinct(f: AggFn) -> bool {
    f is CountDistinct || f is SumDistinct || f is AvgDistinct
}

pub open spec fn agg_tok(f: AggFn) -> K {
    match f {
        AggFn::Count => K::Count,
        AggFn::Sum => K::Sum,
        AggFn::Min => K::Min,
        AggFn::Max => K::Max,
        AggFn::Avg => K::Avg,
        AggFn::CountDistinct => K::Count,
        AggFn::SumDistinct => K::Sum,
        AggFn::AvgDistinct => K::Avg,
    }
}

/// The tokens of an aggregate before its argument.
pub open spec fn y_agg(f: AggFn) -> Seq<STok> {
    if of_distinct(f) {
        seq![Tok::K(agg_tok(f)), Tok::K(K::LParen), Tok::K(K::Distinct)]
    } else {
        seq![Tok::K(agg_tok(f)), Tok::K(K::LParen)]
    }
}

pub open spec fn y_col(q: Option<Name>, c: Name) -> Seq<STok> {
    match q {
        Some(t) => seq![Tok::Id(t), Tok::K(K::Dot), Tok::Id(c)],
        None => seq![Tok::Id(c)],
    }
}

pub open spec fn y_not(n: bool) -> Seq<STok> {
    if n {
        k(K::Not)
    } else {
        Seq::empty()
    }
}

pub open spec fn y_expr(e: SExpr) -> Seq<STok>
    decreases e,
{
    match e {
        Expr::Num(n) => seq![Tok::Num(n)],
        Expr::Str(t) => seq![Tok::Str(t)],
        Expr::Null => k(K::Null),
        Expr::Type(t) => k(ty_tok(t)),
        Expr::Bool(b) => k(if b { K::True } else { K::False }),
        Expr::Param(n) => seq![Tok::Param(n)],
        Expr::Sub(u, k) => seq![Tok::Sub(u, k)],
        Expr::Col(q, c) => y_col(q, c),
        Expr::Paren(x) => k(K::LParen) + y_expr(*x) + k(K::RParen),
        Expr::Not(x) => k(K::Not) + y_expr(*x),
        Expr::Neg(x) => k(K::Minus) + y_expr(*x),
        Expr::IsNull(x, n) => y_expr(*x) + if n { seq![Tok::K(K::Is), Tok::K(K::Not), Tok::K(K::Null)] } else {
            seq![Tok::K(K::Is), Tok::K(K::Null)]
        },
        Expr::Bin(o, l, r) => y_expr(*l) + k(op_tok(o)) + y_expr(*r),
        Expr::NotLike(l, r) => y_expr(*l) + (seq![Tok::K(K::Not), Tok::K(K::Like)] + y_expr(*r)),
        Expr::In(x, n, l) => y_expr(*x) + (y_not(n) + (seq![Tok::K(K::In), Tok::K(K::LParen)] + (y_expr(*l) + k(K::RParen)))),
        Expr::Between(x, n, a, b) => y_expr(*x) + (y_not(n) + (k(K::Between) + (y_expr(*a) + (k(K::And) + y_expr(*b))))),
        Expr::Case(s, x) => (if s { k(K::Case) } else { seq![Tok::K(K::Case), Tok::K(K::When)] }) + y_expr(*x) + k(K::End),
        Expr::Call(f, x) => seq![Tok::Id(f), Tok::K(K::LParen)] + y_expr(*x) + k(K::RParen),
        Expr::CountStar => seq![Tok::K(K::Count), Tok::K(K::LParen), Tok::K(K::Star), Tok::K(K::RParen)],
        Expr::Agg(f, x) => y_agg(f) + y_expr(*x) + k(K::RParen),
    }
}

/// A comparison of what a comparison gives, without parentheses: `a = b < c`, or `a IS NULL < b`. It is no expression. SQLite reads the first as `a = (b < c)`, from the
/// left it is `(a = b) < c`, and the types fit both; PostgreSQL refuses it as well.
pub open spec fn chained(o: BinOp, l: SExpr) -> bool {
    prec(o) == 4 && level(l) == 4
}

/// Precedence and left associativity: an operand that binds looser than its place allows must be a `Paren`.
pub open spec fn prec_ok(e: SExpr) -> bool
    decreases e,
{
    match e {
        Expr::Paren(x) => prec_ok(*x) && level(*x) >= 1,
        Expr::Not(x) => prec_ok(*x) && level(*x) >= 3,
        Expr::Neg(x) => prec_ok(*x) && level(*x) >= 7,
        Expr::IsNull(x, _) => prec_ok(*x) && level(*x) >= 4,
        Expr::Bin(o, l, r) => prec_ok(*l) && prec_ok(*r) && level(*l) >= prec(o) && level(*r) > prec(o) && !chained(o, *l),
        Expr::NotLike(l, r) => prec_ok(*l) && prec_ok(*r) && level(*l) >= 4 && level(*r) > 4,
        Expr::In(x, _, l) => prec_ok(*x) && prec_ok(*l) && level(*x) >= 4 && level(*l) >= 0,
        Expr::Between(x, _, a, b) => prec_ok(*x) && prec_ok(*a) && prec_ok(*b) && level(*x) >= 4 && level(*a) > 4 && level(*b) > 4,
        Expr::Case(_, x) => prec_ok(*x),
        Expr::Call(_, x) => prec_ok(*x) && level(*x) >= 0,
        Expr::Agg(_, x) => prec_ok(*x) && level(*x) >= 1,
        _ => true,
    }
}

pub open spec fn larger(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

pub open spec fn height(e: SExpr) -> nat
    decreases e,
{
    match e {
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Agg(_, x) | Expr::Case(_, x) | Expr::Call(_, x) =>
            height(*x) + 1,
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) | Expr::In(l, _, r) => larger(height(*l), height(*r)) + 1,
        Expr::Between(x, _, a, b) => larger(height(*x), larger(height(*a), height(*b))) + 1,
        _ => 1,
    }
}

pub open spec fn wf_expr(e: SExpr) -> bool {
    prec_ok(e) && level(e) >= 1 && height(e) <= MAX_DEPTH
}

/// A comma-separated list.
pub open spec fn y_list<V>(s: Seq<V>, y: spec_fn(V) -> Seq<STok>) -> Seq<STok>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.len() == 1 {
        y(s[0])
    } else {
        y(s[0]) + k(K::Comma) + y_list(s.skip(1), y)
    }
}

/// Items one after another, without a separator.
pub open spec fn y_cat<V>(s: Seq<V>, y: spec_fn(V) -> Seq<STok>) -> Seq<STok>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        y(s[0]) + y_cat(s.skip(1), y)
    }
}

/// `kw item`, or nothing.
pub open spec fn y_opt<V>(kw: Seq<STok>, o: Option<V>, y: spec_fn(V) -> Seq<STok>) -> Seq<STok> {
    match o {
        Some(v) => kw + y(v),
        None => Seq::empty(),
    }
}

/// `kw list`, or nothing for the empty list.
pub open spec fn y_optl<V>(kw: Seq<STok>, s: Seq<V>, y: spec_fn(V) -> Seq<STok>) -> Seq<STok> {
    if s.len() == 0 {
        Seq::empty()
    } else {
        kw + y_list(s, y)
    }
}

pub open spec fn y_name(n: Name) -> Seq<STok> {
    seq![Tok::Id(n)]
}

/// `(a, b, ..)`
pub open spec fn y_names(s: Seq<Name>) -> Seq<STok> {
    k(K::LParen) + y_list(s, |n: Name| y_name(n)) + k(K::RParen)
}

pub open spec fn y_tuple(s: Seq<SExpr>) -> Seq<STok> {
    k(K::LParen) + y_list(s, |e: SExpr| y_expr(e)) + k(K::RParen)
}

pub open spec fn wf_tuple(s: Seq<SExpr>) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> wf_expr(#[trigger] s[i])
}

pub open spec fn ty_tok(t: Ty) -> K {
    match t {
        Ty::Bool => K::Boolean,
        Ty::Int => K::Integer,
        Ty::Text => K::Text,
    }
}

pub open spec fn y_con(c: ColCon) -> Seq<STok> {
    match c {
        ColCon::NotNull => seq![Tok::K(K::Not), Tok::K(K::Null)],
        ColCon::PrimaryKey => seq![Tok::K(K::Primary), Tok::K(K::Key)],
        ColCon::Unique => k(K::Unique),
    }
}

pub open spec fn w_cascade() -> Name {
    b"cascade"@
}

pub open spec fn w_no() -> Name {
    b"no"@
}

pub open spec fn w_action() -> Name {
    b"action"@
}

pub open spec fn y_ondel(a: Option<FkAct>) -> Seq<STok> {
    match a {
        None => Seq::empty(),
        Some(FkAct::Keep) => seq![Tok::K(K::On), Tok::K(K::Delete), Tok::Id(w_no()), Tok::Id(w_action())],
        Some(FkAct::Cascade) => seq![Tok::K(K::On), Tok::K(K::Delete), Tok::Id(w_cascade())],
        Some(FkAct::SetNull) => seq![Tok::K(K::On), Tok::K(K::Delete), Tok::K(K::Set), Tok::K(K::Null)],
    }
}

/// `REFERENCES t [(a, ..)] [ON DELETE NO ACTION | CASCADE | SET NULL]`
pub open spec fn y_fk(f: SFk) -> Seq<STok> {
    seq![Tok::K(K::References), Tok::Id(f.table)] + ((if f.cols.len() == 0 {
        Seq::empty()
    } else {
        y_names(f.cols)
    }) + y_ondel(f.act))
}

pub open spec fn y_colitem(c: SColItem) -> Seq<STok> {
    match c {
        SColItem::Is(c) => y_con(c),
        SColItem::Check(e) => k(K::Check) + y_tuple(seq![e]),
        SColItem::Refs(f) => y_fk(f),
    }
}

pub open spec fn wf_colitem(c: SColItem) -> bool {
    c matches SColItem::Check(e) ==> wf_expr(e)
}

pub open spec fn wf_def(d: SDef) -> bool {
    forall|i: int| 0 <= i < d.cons.len() ==> wf_colitem(#[trigger] d.cons[i])
}

pub open spec fn wf_coldef(c: SColDef) -> bool {
    &&& forall|i: int| 0 <= i < c.cons.len() ==> wf_colitem(#[trigger] c.cons[i])
    &&& c.def matches Some(d) ==> wf_def(d)
}

/// With the comma before it.
pub open spec fn y_tabcon(c: STabCon) -> Seq<STok> {
    match c {
        STabCon::PrimaryKey(ns) => seq![Tok::K(K::Comma), Tok::K(K::Primary), Tok::K(K::Key)] + y_names(ns),
        STabCon::Unique(ns) => seq![Tok::K(K::Comma), Tok::K(K::Unique)] + y_names(ns),
        STabCon::Check(e) => seq![Tok::K(K::Comma), Tok::K(K::Check)] + y_tuple(seq![e]),
        STabCon::Refs(ns, f) => seq![Tok::K(K::Comma), Tok::K(K::Foreign), Tok::K(K::Key)] + (y_names(ns) + y_fk(f)),
    }
}

pub open spec fn wf_tabcon(c: STabCon) -> bool {
    match c {
        STabCon::PrimaryKey(ns) | STabCon::Unique(ns) | STabCon::Refs(ns, _) => ns.len() > 0,
        STabCon::Check(e) => wf_expr(e),
    }
}

pub open spec fn y_lit(l: Lit<Name>) -> Seq<STok> {
    match l {
        Lit::Null => k(K::Null),
        Lit::Bool(b) => k(if b { K::True } else { K::False }),
        Lit::Num(n) => seq![Tok::Num(n)],
        Lit::Neg(n) => seq![Tok::K(K::Minus), Tok::Num(n)],
        Lit::Str(s) => seq![Tok::Str(s)],
    }
}

pub open spec fn y_def(d: SDef) -> Seq<STok> {
    y_lit(d.lit) + y_cat(d.cons, |x: SColItem| y_colitem(x))
}

pub open spec fn y_coldef(c: SColDef) -> Seq<STok> {
    seq![Tok::Id(c.name), Tok::K(ty_tok(c.ty))] + (y_cat(c.cons, |x: SColItem| y_colitem(x)) + y_opt(k(K::Default), c.def, |d: SDef| y_def(d)))
}

pub open spec fn y_colref(c: SColRef) -> Seq<STok> {
    y_col(c.table, c.name)
}

pub open spec fn y_item(i: SItem) -> Seq<STok> {
    y_expr(i.e) + y_opt(k(K::As), i.alias, |n: Name| y_name(n))
}

pub open spec fn wf_item(i: SItem) -> bool {
    wf_expr(i.e)
}

pub open spec fn y_tref(t: STableRef) -> Seq<STok> {
    y_name(t.table) + y_opt(if t.with_as { k(K::As) } else { Seq::empty() }, t.alias, |n: Name| y_name(n))
}

/// Without an alias there is no AS to record.
pub open spec fn wf_tref(t: STableRef) -> bool {
    t.alias is None ==> !t.with_as
}

pub open spec fn y_kind(j: JoinKind) -> Seq<STok> {
    match j {
        JoinKind::Comma => k(K::Comma),
        JoinKind::Cross => seq![Tok::K(K::Cross), Tok::K(K::Join)],
        JoinKind::Plain => k(K::Join),
        JoinKind::Inner => seq![Tok::K(K::Inner), Tok::K(K::Join)],
        JoinKind::Left => seq![Tok::K(K::Left), Tok::K(K::Join)],
        JoinKind::LeftOuter => seq![Tok::K(K::Left), Tok::K(K::Outer), Tok::K(K::Join)],
        JoinKind::Right => seq![Tok::K(K::Right), Tok::K(K::Join)],
        JoinKind::RightOuter => seq![Tok::K(K::Right), Tok::K(K::Outer), Tok::K(K::Join)],
        JoinKind::Full => seq![Tok::K(K::Full), Tok::K(K::Join)],
        JoinKind::FullOuter => seq![Tok::K(K::Full), Tok::K(K::Outer), Tok::K(K::Join)],
    }
}

/// `, t` or `CROSS JOIN t` have no ON; the others must have it.
pub open spec fn has_on(j: JoinKind) -> bool {
    !(j is Comma || j is Cross)
}

pub open spec fn y_join(j: SJoinItem) -> Seq<STok> {
    y_kind(j.kind) + (y_tref(j.t) + match j.on {
        Some(e) => k(K::On) + y_expr(e),
        None => Seq::empty(),
    })
}

pub open spec fn wf_opt(o: Option<SExpr>) -> bool {
    o matches Some(e) ==> wf_expr(e)
}

pub open spec fn wf_join(j: SJoinItem) -> bool {
    wf_tref(j.t) && wf_opt(j.on) && (j.on is Some <==> has_on(j.kind))
}

pub open spec fn y_order(o: SOrderItem) -> Seq<STok> {
    y_expr(o.e) + match o.dir {
        Some(true) => k(K::Desc),
        Some(false) => k(K::Asc),
        None => Seq::empty(),
    }
}

pub open spec fn wf_order(o: SOrderItem) -> bool {
    wf_expr(o.e)
}

pub open spec fn y_set(s: SSetItem) -> Seq<STok> {
    seq![Tok::Id(s.name), Tok::K(K::Eq)] + y_expr(s.e)
}

pub open spec fn wf_set(s: SSetItem) -> bool {
    wf_expr(s.e)
}

pub open spec fn is_num(e: SExpr) -> bool {
    e is Num || e is Param
}

pub open spec fn y_limit(l: SLimitC) -> Seq<STok> {
    y_expr(l.n) + y_opt(k(K::Offset), l.off, |e: SExpr| y_expr(e))
}

pub open spec fn wf_limit(l: SLimitC) -> bool {
    is_num(l.n) && (l.off matches Some(e) ==> is_num(e))
}

pub open spec fn y_where(w: Option<SExpr>) -> Seq<STok> {
    y_opt(k(K::Where), w, |e: SExpr| y_expr(e))
}

pub open spec fn y_items(s: Seq<SItem>) -> Seq<STok> {
    if s.len() == 0 {
        k(K::Star)
    } else {
        y_list(s, |i: SItem| y_item(i))
    }
}

pub open spec fn y_distinct(d: bool) -> Seq<STok> {
    if d {
        k(K::Distinct)
    } else {
        Seq::empty()
    }
}

/// `SELECT [DISTINCT] items [FROM t {, t | CROSS JOIN t | [INNER | {LEFT | RIGHT | FULL} [OUTER]] JOIN t ON e}] [WHERE e] [GROUP BY cols] [HAVING e] [ORDER BY keys] [LIMIT n [OFFSET m]]`
pub open spec fn y_select(s: SSelect) -> Seq<STok> {
    k(K::Select) + (y_distinct(s.distinct) + (y_items(s.items) + (y_opt(k(K::From), s.from, |t: STableRef| y_tref(t)) + (y_cat(
        s.joins,
        |j: SJoinItem| y_join(j),
    ) + (y_where(s.wher) + (y_optl(seq![Tok::K(K::Group), Tok::K(K::By)], s.group, |c: SColRef| y_colref(c)) + (y_opt(
        k(K::Having),
        s.having,
        |e: SExpr| y_expr(e),
    ) + (y_optl(seq![Tok::K(K::Order), Tok::K(K::By)], s.order, |o: SOrderItem| y_order(o)) + y_opt(
        k(K::Limit),
        s.limit,
        |l: SLimitC| y_limit(l),
    )))))))))
}

pub open spec fn wf_select(s: SSelect) -> bool {
    &&& forall|i: int| 0 <= i < s.items.len() ==> wf_item(#[trigger] s.items[i])
    &&& s.from matches Some(t) ==> wf_tref(t)
    &&& s.from is None ==> s.joins.len() == 0
    &&& forall|i: int| 0 <= i < s.joins.len() ==> wf_join(#[trigger] s.joins[i])
    &&& wf_opt(s.wher)
    &&& wf_opt(s.having)
    &&& forall|i: int| 0 <= i < s.order.len() ==> wf_order(#[trigger] s.order[i])
    &&& s.limit matches Some(l) ==> wf_limit(l)
}

/// Without ORDER BY and LIMIT.
pub open spec fn bare(q: SSelect) -> bool {
    q.order.len() == 0 && q.limit is None
}

/// The last SELECT of a UNION as it is written: what orders and limits the whole stands behind it.
pub open spec fn last_text(c: SComp) -> SSelect {
    if c.arms.len() == 0 {
        c.q
    } else {
        SSelect { order: c.order, limit: c.limit, ..c.q }
    }
}

pub open spec fn y_arm(a: SArm) -> Seq<STok> {
    y_select(a.q) + if a.all {
        seq![Tok::K(K::Union), Tok::K(K::All)]
    } else {
        k(K::Union)
    }
}

pub open spec fn y_comp(c: SComp) -> Seq<STok> {
    y_cat(c.arms, |a: SArm| y_arm(a)) + y_select(last_text(c))
}

pub open spec fn wf_comp(c: SComp) -> bool {
    &&& forall|i: int| 0 <= i < c.arms.len() ==> wf_select((#[trigger] c.arms[i]).q) && bare(c.arms[i].q)
    &&& wf_select(last_text(c))
    &&& if c.arms.len() == 0 {
        c.order =~= Seq::empty() && c.limit is None
    } else {
        c.q.order =~= Seq::empty() && c.q.limit is None
    }
}

// RENAME, TO, CONFLICT, DO and NOTHING are no keywords: columns can have these names.

pub open spec fn w_rename() -> Name {
    b"rename"@
}

pub open spec fn w_to() -> Name {
    b"to"@
}

pub open spec fn y_word(word: bool) -> Seq<STok> {
    if word {
        k(K::Column)
    } else {
        Seq::empty()
    }
}

/// `RENAME TO n | RENAME [COLUMN] a TO b | DROP [COLUMN] a`
pub open spec fn y_alter(a: SAlter) -> Seq<STok> {
    match a {
        SAlter::RenameTable(n) => seq![Tok::Id(w_rename()), Tok::Id(w_to()), Tok::Id(n)],
        SAlter::RenameColumn { word, from, to } => seq![Tok::Id(w_rename())] + (y_word(word) + seq![Tok::Id(from), Tok::Id(w_to()), Tok::Id(to)]),
        SAlter::DropColumn { word, col } => k(K::Drop) + (y_word(word) + seq![Tok::Id(col)]),
    }
}

pub open spec fn w_conflict() -> Name {
    b"conflict"@
}

pub open spec fn w_do() -> Name {
    b"do"@
}

pub open spec fn w_nothing() -> Name {
    b"nothing"@
}

pub open spec fn y_act(a: SOnAct) -> Seq<STok> {
    match a {
        SOnAct::Nothing => seq![Tok::Id(w_nothing())],
        SOnAct::Update { sets, wher } => seq![Tok::K(K::Update), Tok::K(K::Set)] + (y_list(sets, |x: SSetItem| y_set(x)) + y_where(wher)),
    }
}

pub open spec fn y_on(on: SOn) -> Seq<STok> {
    seq![Tok::K(K::On), Tok::Id(w_conflict())] + ((if on.cols.len() == 0 {
        Seq::empty()
    } else {
        y_names(on.cols)
    }) + (seq![Tok::Id(w_do())] + y_act(on.act)))
}

pub open spec fn wf_on(on: SOn) -> bool {
    on.act matches SOnAct::Update { sets, wher } ==> sets.len() > 0 && wf_opt(wher) && forall|i: int|
        0 <= i < sets.len() ==> wf_set(#[trigger] sets[i])
}

/// `IF NOT EXISTS`, or `IF EXISTS`. IF is no keyword.
pub open spec fn y_if(create: bool) -> Seq<STok> {
    if create {
        seq![Tok::Id(w_if()), Tok::K(K::Not), Tok::K(K::Exists)]
    } else {
        seq![Tok::Id(w_if()), Tok::K(K::Exists)]
    }
}

pub open spec fn w_if() -> Name {
    b"if"@
}

pub open spec fn makes(s: SStmt) -> bool {
    s is Create || s is CreateIndex
}

/// The number of tokens before IF: those up to TABLE or INDEX.
pub open spec fn if_place(s: SStmt) -> int {
    if s matches SStmt::CreateIndex { uniq, .. } && uniq {
        3
    } else {
        2
    }
}

pub open spec fn y_stmt(s: SStmt) -> Seq<STok>
    decreases s,
{
    match s {
        SStmt::Create { name, cols, cons } => seq![Tok::K(K::Create), Tok::K(K::Table), Tok::Id(name), Tok::K(K::LParen)] + (y_list(
            cols,
            |c: SColDef| y_coldef(c),
        ) + (y_cat(cons, |c: STabCon| y_tabcon(c)) + k(K::RParen))),
        SStmt::Drop { name } => seq![Tok::K(K::Drop), Tok::K(K::Table), Tok::Id(name)],
        SStmt::CreateIndex { name, table, cols, uniq } => (if uniq {
            seq![Tok::K(K::Create), Tok::K(K::Unique)]
        } else {
            seq![Tok::K(K::Create)]
        }) + seq![
            Tok::K(K::Index),
            Tok::Id(name),
            Tok::K(K::On),
            Tok::Id(table),
        ] + y_names(cols),
        SStmt::DropIndex { name, table } => seq![
            Tok::K(K::Drop),
            Tok::K(K::Index),
            Tok::Id(name),
            Tok::K(K::On),
            Tok::Id(table),
        ],
        SStmt::AddColumn { table, word, col } => (seq![Tok::K(K::Alter), Tok::K(K::Table), Tok::Id(table), Tok::K(K::AddColumn)] + (if word {
            k(K::Column)
        } else {
            Seq::empty()
        })) + y_coldef(col),
        SStmt::Alter { table, act } => seq![Tok::K(K::Alter), Tok::K(K::Table), Tok::Id(table)] + y_alter(act),
        SStmt::Insert { table, cols, rows } => seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + ((if cols.len() == 0 {
            Seq::empty()
        } else {
            y_names(cols)
        }) + (k(K::Values) + y_list(rows, |r: Seq<SExpr>| y_tuple(r)))),
        SStmt::InsertSelect { table, cols, q } => seq![Tok::K(K::Insert), Tok::K(K::Into), Tok::Id(table)] + ((if cols.len() == 0 {
            Seq::empty()
        } else {
            y_names(cols)
        }) + y_comp(q)),
        SStmt::Upsert { src, on } => y_stmt(*src) + y_on(on),
        SStmt::Select(q) => y_comp(q),
        SStmt::Update { table, sets, wher } => seq![Tok::K(K::Update), Tok::Id(table), Tok::K(K::Set)] + (y_list(
            sets,
            |x: SSetItem| y_set(x),
        ) + y_where(wher)),
        SStmt::Delete { table, wher } => seq![Tok::K(K::Delete), Tok::K(K::From), Tok::Id(table)] + y_where(wher),
        SStmt::Begin => k(K::Begin),
        SStmt::Commit => k(K::Commit),
        SStmt::Rollback => k(K::Rollback),
        // `parse_stmt::is_text`: it is said by more than one sequence of tokens
        SStmt::With { .. } => Seq::empty(),
        SStmt::Returning { stmt: main, items } => y_stmt(*main) + (k(K::Returning) + y_items(items)),
        SStmt::IfNeeded { stmt: main } => y_stmt(*main).take(if_place(*main)) + (y_if(makes(*main)) + y_stmt(*main).skip(if_place(*main))),
    }
}

pub open spec fn wf_stmt(s: SStmt) -> bool
    decreases s,
{
    match s {
        SStmt::Create { name, cols, cons } => cols.len() > 0 && (forall|i: int|
            0 <= i < cons.len() ==> wf_tabcon(#[trigger] cons[i])) && (forall|i: int| 0 <= i < cols.len() ==> wf_coldef(#[trigger] cols[i])),
        SStmt::AddColumn { table, word, col } => wf_coldef(col),
        SStmt::CreateIndex { name, table, cols, uniq } => cols.len() > 0,
        SStmt::Insert { table, cols, rows } => rows.len() > 0 && forall|i: int|
            0 <= i < rows.len() ==> wf_tuple(#[trigger] rows[i]),
        SStmt::InsertSelect { table, cols, q } => wf_comp(q),
        SStmt::Upsert { src, on } => (*src is Insert || *src is InsertSelect) && wf_stmt(*src) && wf_on(on),
        SStmt::Select(q) => wf_comp(q),
        SStmt::Update { table, sets, wher } => sets.len() > 0 && wf_opt(wher) && forall|i: int|
            0 <= i < sets.len() ==> wf_set(#[trigger] sets[i]),
        SStmt::Delete { table, wher } => wf_opt(wher),
        SStmt::With { .. } => false,
        SStmt::Returning { stmt: main, items } => gives_back(*main) && wf_stmt(*main) && forall|i: int|
            0 <= i < items.len() ==> wf_item(#[trigger] items[i]),
        SStmt::IfNeeded { stmt: main } => (*main is Create || *main is Drop || *main is CreateIndex || *main is DropIndex) && wf_stmt(*main),
        _ => true,
    }
}

/// `s` is the text of statement `t`: its tokens, and an optional semicolon.
pub open spec fn says(s: Seq<STok>, t: SStmt) -> bool {
    wf_stmt(t) && (s == y_stmt(t) || s == y_stmt(t) + k(K::Semi))
}

} // verus!
