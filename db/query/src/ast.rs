//! Tokens and syntax trees. A tree keeps everything the text says except spacing, case and optional spellings the lexer
//! folds, parentheses included, so that `grammar::y_*` can give back its exact tokens. `Tok` and `Expr` are generic in the
//! byte-string type (`Vec<u8>` in code, `Seq<u8>` in specifications); the other trees have a code type and a view type.
use vstd::prelude::*;

verus! {

/// Keywords and punctuation.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum K {
    All, Alter, AddColumn, Column,
    And, As, Asc, Avg, Begin, Between, Boolean, By, Case, Check, Commit, Count, Create, Cross, Default, Delete, Desc, Distinct, Drop, Else, End, Exists, False, Foreign, From, Group, Having,
    Full, In, Index, Inner, Insert, Integer, Into, Is, Join, Key, Left, Like, Limit, Max, Min, Not, Null, Offset, On, Or, Order, Outer, Primary, References, Returning, Right, Rollback,
    Select, Set, Sum, Table, Text, Then, True, Union, Unique, Update, Values, When, Where,
    LParen, RParen, Comma, Dot, Semi, Star, Bars, Plus, Minus, Slash, Percent, Eq, Ne, Lt, Le, Gt, Ge,
}

/// What a subquery is used for, which decides how many of its rows count.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Use {
    /// `EXISTS (SELECT ..)`
    Exists,
    /// `x [NOT] IN (SELECT ..)`
    List,
    /// `(SELECT ..)` as a value.
    Value,
}

pub enum Tok<T> {
    K(K),
    Id(T),
    Str(T),
    Num(u64),
    Param(u64),
    /// In place of the `k`-th subquery (`fold::fold`); the lexer gives none.
    Sub(Use, u64),
}

pub type Token = Tok<Vec<u8>>;

pub type STok = Tok<Seq<u8>>;

pub type Name = Seq<u8>;

impl View for Tok<Vec<u8>> {
    type V = Tok<Seq<u8>>;

    open spec fn view(&self) -> Tok<Seq<u8>> {
        match *self {
            Tok::K(k) => Tok::K(k),
            Tok::Id(t) => Tok::Id(t@),
            Tok::Str(t) => Tok::Str(t@),
            Tok::Num(n) => Tok::Num(n),
            Tok::Param(n) => Tok::Param(n),
            Tok::Sub(u, k) => Tok::Sub(u, k),
        }
    }
}

pub open spec fn toks(s: Seq<Token>) -> Seq<STok> {
    s.map_values(|t: Token| t@)
}

/// The last four only separate: the operands of IN and of a function, and the parts of CASE.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum BinOp {
    Or, And, Eq, Ne, Lt, Le, Gt, Ge, Like, Add, Sub, Cat, Mul, Div, Rem,
    /// `x AS type`, in CAST
    As,
    Comma, Then, When, Else,
}

#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum AggFn {
    Count, Sum, Min, Max, Avg,
    /// `COUNT(DISTINCT x)`
    CountDistinct,
    SumDistinct,
    AvgDistinct,
}

pub enum Expr<T> {
    Num(u64),
    Str(T),
    Null,
    Bool(bool),
    /// The name of a type, in CAST.
    Type(Ty),
    /// `$n`, counted from 1.
    Param(u64),
    /// The `k`-th subquery, counted from 0. `x IN (SELECT ..)` is `In(x, false, Sub(Use::List, k))`.
    Sub(Use, u64),
    /// `[table.]column`
    Col(Option<T>, T),
    Paren(Box<Expr<T>>),
    Not(Box<Expr<T>>),
    Neg(Box<Expr<T>>),
    /// `e IS NULL`, or `e IS NOT NULL` when the flag is set.
    IsNull(Box<Expr<T>>, bool),
    Bin(BinOp, Box<Expr<T>>, Box<Expr<T>>),
    /// `a NOT LIKE b`; without the NOT it is a `Bin`.
    NotLike(Box<Expr<T>>, Box<Expr<T>>),
    /// `e [NOT] IN (list)`; the list is `Bin(Comma, Bin(Comma, a, b), c)`.
    In(Box<Expr<T>>, bool, Box<Expr<T>>),
    /// `e [NOT] BETWEEN a AND b`
    Between(Box<Expr<T>>, bool, Box<Expr<T>>, Box<Expr<T>>),
    /// `CASE WHEN body END`, or `CASE body END` when the flag is set. `body` is all between, with THEN, WHEN and ELSE as operators:
    /// `c THEN v WHEN d THEN w ELSE x`, after `e WHEN` in the second form.
    Case(bool, Box<Expr<T>>),
    /// `f(list)`
    Call(T, Box<Expr<T>>),
    /// `COUNT(*)`
    CountStar,
    Agg(AggFn, Box<Expr<T>>),
}

pub type PExpr = Expr<Vec<u8>>;

pub type SExpr = Expr<Seq<u8>>;

pub open spec fn oname(o: Option<Vec<u8>>) -> Option<Name> {
    match o {
        Some(t) => Some(t@),
        None => None,
    }
}

pub open spec fn ev(e: PExpr) -> SExpr
    decreases e,
{
    match e {
        Expr::Num(n) => Expr::Num(n),
        Expr::Str(t) => Expr::Str(t@),
        Expr::Null => Expr::Null,
        Expr::Bool(b) => Expr::Bool(b),
        Expr::Type(t) => Expr::Type(t),
        Expr::Param(n) => Expr::Param(n),
        Expr::Sub(u, k) => Expr::Sub(u, k),
        Expr::Col(q, c) => Expr::Col(oname(q), c@),
        Expr::Paren(x) => Expr::Paren(Box::new(ev(*x))),
        Expr::Not(x) => Expr::Not(Box::new(ev(*x))),
        Expr::Neg(x) => Expr::Neg(Box::new(ev(*x))),
        Expr::IsNull(x, n) => Expr::IsNull(Box::new(ev(*x)), n),
        Expr::Bin(o, l, r) => Expr::Bin(o, Box::new(ev(*l)), Box::new(ev(*r))),
        Expr::NotLike(l, r) => Expr::NotLike(Box::new(ev(*l)), Box::new(ev(*r))),
        Expr::In(x, n, l) => Expr::In(Box::new(ev(*x)), n, Box::new(ev(*l))),
        Expr::Between(x, n, a, b) => Expr::Between(Box::new(ev(*x)), n, Box::new(ev(*a)), Box::new(ev(*b))),
        Expr::Case(s, x) => Expr::Case(s, Box::new(ev(*x))),
        Expr::Call(f, x) => Expr::Call(f@, Box::new(ev(*x))),
        Expr::CountStar => Expr::CountStar,
        Expr::Agg(f, x) => Expr::Agg(f, Box::new(ev(*x))),
    }
}

/// Column types; also what the lexer makes of INT, INTEGER, BIGINT / TEXT / BOOLEAN, BOOL.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Ty {
    Bool, Int, Text,
}

#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum ColCon {
    NotNull, PrimaryKey, Unique,
}

/// A constraint in the definition of a column.
pub enum ColItem {
    Is(ColCon),
    Check(PExpr),
    Refs(Fk),
}

pub enum SColItem {
    Is(ColCon),
    Check(SExpr),
    Refs(SFk),
}

/// What a DELETE does with the rows whose parent it takes away.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum FkAct {
    /// It fails, if they are there when it is done.
    Keep,
    /// They go too.
    Cascade,
    /// They have a parent no more.
    SetNull,
}

/// `REFERENCES table [(a, ..)] [ON DELETE ..]`; no columns are those of its primary key.
pub struct Fk {
    pub table: Vec<u8>,
    pub cols: Vec<Vec<u8>>,
    pub act: Option<FkAct>,
}

pub struct SFk {
    pub table: Name,
    pub cols: Seq<Name>,
    pub act: Option<FkAct>,
}

impl View for Fk {
    type V = SFk;

    open spec fn view(&self) -> SFk {
        SFk { table: self.table@, cols: names(self.cols@), act: self.act }
    }
}

impl View for ColItem {
    type V = SColItem;

    open spec fn view(&self) -> SColItem {
        match *self {
            ColItem::Is(c) => SColItem::Is(c),
            ColItem::Check(e) => SColItem::Check(ev(e)),
            ColItem::Refs(f) => SColItem::Refs(f@),
        }
    }
}

pub open spec fn items(s: Seq<ColItem>) -> Seq<SColItem> {
    s.map_values(|x: ColItem| x@)
}

/// `, PRIMARY KEY (a, ..)`, `, UNIQUE (a, ..)`, `, CHECK (e)` or `, FOREIGN KEY (a, ..) REFERENCES ..`, after the columns of a table.
pub enum TabCon {
    PrimaryKey(Vec<Vec<u8>>),
    Unique(Vec<Vec<u8>>),
    Check(PExpr),
    Refs(Vec<Vec<u8>>, Fk),
}

pub enum STabCon {
    PrimaryKey(Seq<Name>),
    Unique(Seq<Name>),
    Check(SExpr),
    Refs(Seq<Name>, SFk),
}

/// A literal; `Neg` has a `-` before the number.
pub enum Lit<B> {
    Null,
    Bool(bool),
    Num(u64),
    Neg(u64),
    Str(B),
}

/// `DEFAULT literal`, and the constraints after it.
pub struct Def {
    pub lit: Lit<Vec<u8>>,
    pub cons: Vec<ColItem>,
}

pub struct SDef {
    pub lit: Lit<Name>,
    pub cons: Seq<SColItem>,
}

/// `name type con* [DEFAULT literal con*]`, `con` being NOT NULL, PRIMARY KEY, UNIQUE, CHECK (e) or REFERENCES ..
pub struct ColDef {
    pub name: Vec<u8>,
    pub ty: Ty,
    pub cons: Vec<ColItem>,
    pub def: Option<Def>,
}

pub struct SColDef {
    pub name: Name,
    pub ty: Ty,
    pub cons: Seq<SColItem>,
    pub def: Option<SDef>,
}

/// `[table.]column`, in GROUP BY.
pub struct ColRef {
    pub table: Option<Vec<u8>>,
    pub name: Vec<u8>,
}

pub struct SColRef {
    pub table: Option<Name>,
    pub name: Name,
}

/// `expr [AS alias]`
pub struct Item {
    pub e: PExpr,
    pub alias: Option<Vec<u8>>,
}

pub struct SItem {
    pub e: SExpr,
    pub alias: Option<Name>,
}

/// `table [[AS] alias]`
pub struct TableRef {
    pub table: Vec<u8>,
    pub alias: Option<Vec<u8>>,
    pub with_as: bool,
}

pub struct STableRef {
    pub table: Name,
    pub alias: Option<Name>,
    pub with_as: bool,
}

/// `, table` or `JOIN table ON expr`
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum JoinKind {
    /// `,`
    Comma,
    /// `CROSS JOIN`
    Cross,
    /// `JOIN`
    Plain,
    /// `INNER JOIN`
    Inner,
    /// `LEFT JOIN`
    Left,
    /// `LEFT OUTER JOIN`
    LeftOuter,
    /// `RIGHT JOIN`
    Right,
    /// `RIGHT OUTER JOIN`
    RightOuter,
    /// `FULL JOIN`
    Full,
    /// `FULL OUTER JOIN`
    FullOuter,
}

pub struct JoinItem {
    pub kind: JoinKind,
    pub t: TableRef,
    pub on: Option<PExpr>,
}

pub struct SJoinItem {
    pub kind: JoinKind,
    pub t: STableRef,
    pub on: Option<SExpr>,
}

/// `expr [ASC | DESC]`: `dir` is `Some(true)` for DESC, `None` when neither is written (ascending).
pub struct OrderItem {
    pub e: PExpr,
    pub dir: Option<bool>,
}

pub struct SOrderItem {
    pub e: SExpr,
    pub dir: Option<bool>,
}

/// `column = expr`
pub struct SetItem {
    pub name: Vec<u8>,
    pub e: PExpr,
}

pub struct SSetItem {
    pub name: Name,
    pub e: SExpr,
}

/// `LIMIT n [OFFSET m]`, each a number or a parameter.
pub struct LimitC {
    pub n: PExpr,
    pub off: Option<PExpr>,
}

pub struct SLimitC {
    pub n: SExpr,
    pub off: Option<SExpr>,
}

/// An empty `items` is `*`; an empty `from` is no FROM clause; `joins` follow the first table.
pub struct Select {
    pub distinct: bool,
    pub items: Vec<Item>,
    pub from: Option<TableRef>,
    pub joins: Vec<JoinItem>,
    pub wher: Option<PExpr>,
    pub group: Vec<ColRef>,
    pub having: Option<PExpr>,
    pub order: Vec<OrderItem>,
    pub limit: Option<LimitC>,
}

pub struct SSelect {
    pub distinct: bool,
    pub items: Seq<SItem>,
    pub from: Option<STableRef>,
    pub joins: Seq<SJoinItem>,
    pub wher: Option<SExpr>,
    pub group: Seq<SColRef>,
    pub having: Option<SExpr>,
    pub order: Seq<SOrderItem>,
    pub limit: Option<SLimitC>,
}

/// `q UNION [ALL]`, before another SELECT.
pub struct Arm {
    pub q: Select,
    pub all: bool,
}

/// One SELECT, or several joined by UNION: `arms` and then `q`. Then `order` and `limit` are of the whole, and `q` has none.
pub struct Comp {
    pub arms: Vec<Arm>,
    pub q: Select,
    pub order: Vec<OrderItem>,
    pub limit: Option<LimitC>,
}

pub ghost struct SArm {
    pub q: SSelect,
    pub all: bool,
}

pub ghost struct SComp {
    pub arms: Seq<SArm>,
    pub q: SSelect,
    pub order: Seq<SOrderItem>,
    pub limit: Option<SLimitC>,
}

/// `(SELECT ..)` in an expression.
pub struct SubQ {
    pub of: Use,
    pub q: Comp,
    /// Those in it.
    pub subs: Vec<SubQ>,
}

pub ghost struct SSubQ {
    pub of: Use,
    pub q: SComp,
    pub subs: Seq<SSubQ>,
}

#[allow(inconsistent_fields)]
/// What an INSERT does about a row that is in the way of one of its rows.
pub enum OnAct {
    Nothing,
    Update { sets: Vec<SetItem>, wher: Option<PExpr> },
}

/// `ON CONFLICT (cols) DO act`. Without `cols`, whatever row is in the way.
pub struct OnConflict {
    pub cols: Vec<Vec<u8>>,
    pub act: OnAct,
}

#[allow(inconsistent_fields)]
pub enum SOnAct {
    Nothing,
    Update { sets: Seq<SSetItem>, wher: Option<SExpr> },
}

pub ghost struct SOn {
    pub cols: Seq<Name>,
    pub act: SOnAct,
}

/// What ALTER TABLE does. `word`: whether COLUMN is written.
pub enum Alter {
    RenameTable(Vec<u8>),
    RenameColumn { word: bool, from: Vec<u8>, to: Vec<u8> },
    DropColumn { word: bool, col: Vec<u8> },
}

#[allow(inconsistent_fields)]
pub enum SAlter {
    RenameTable(Name),
    RenameColumn { word: bool, from: Name, to: Name },
    DropColumn { word: bool, col: Name },
}

impl View for Alter {
    type V = SAlter;

    open spec fn view(&self) -> SAlter {
        match *self {
            Alter::RenameTable(n) => SAlter::RenameTable(n@),
            Alter::RenameColumn { word, from, to } => SAlter::RenameColumn { word, from: from@, to: to@ },
            Alter::DropColumn { word, col } => SAlter::DropColumn { word, col: col@ },
        }
    }
}

/// In `Insert`, an empty `cols` is no column list.
pub enum Stmt {
    Create { name: Vec<u8>, cols: Vec<ColDef>, cons: Vec<TabCon> },
    Drop { name: Vec<u8> },
    CreateIndex { name: Vec<u8>, table: Vec<u8>, cols: Vec<Vec<u8>>, uniq: bool },
    DropIndex { name: Vec<u8>, table: Vec<u8> },
    /// `word`: whether COLUMN is written.
    AddColumn { table: Vec<u8>, word: bool, col: ColDef },
    Alter { table: Vec<u8>, act: Alter },
    Insert { table: Vec<u8>, cols: Vec<Vec<u8>>, rows: Vec<Vec<PExpr>> },
    InsertSelect { table: Vec<u8>, cols: Vec<Vec<u8>>, q: Comp },
    /// `src` is one of the two before.
    Upsert { src: Box<Stmt>, on: OnConflict },
    Select(Comp),
    Update { table: Vec<u8>, sets: Vec<SetItem>, wher: Option<PExpr> },
    Delete { table: Vec<u8>, wher: Option<PExpr> },
    Begin,
    Commit,
    Rollback,
    /// A statement with subqueries: `main` has `Expr::Sub(i)` and so on for the `i`-th, and a subquery may have those before it.
    With { subs: Vec<SubQ>, main: Box<Stmt> },
    /// `CREATE .. IF NOT EXISTS` and `DROP .. IF EXISTS`, of a table or an index.
    IfNeeded { stmt: Box<Stmt> },
    /// `INSERT`, `UPDATE` or `DELETE`, and `RETURNING items`. No items is `*`.
    Returning { stmt: Box<Stmt>, items: Vec<Item> },
}

#[allow(inconsistent_fields)]
pub enum SStmt {
    Create { name: Name, cols: Seq<SColDef>, cons: Seq<STabCon> },
    Drop { name: Name },
    CreateIndex { name: Name, table: Name, cols: Seq<Name>, uniq: bool },
    DropIndex { name: Name, table: Name },
    AddColumn { table: Name, word: bool, col: SColDef },
    Alter { table: Name, act: SAlter },
    Insert { table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>> },
    InsertSelect { table: Name, cols: Seq<Name>, q: SComp },
    Upsert { src: Box<SStmt>, on: SOn },
    Select(SComp),
    Update { table: Name, sets: Seq<SSetItem>, wher: Option<SExpr> },
    Delete { table: Name, wher: Option<SExpr> },
    Begin,
    Commit,
    Rollback,
    With { subs: Seq<SSubQ>, main: Box<SStmt> },
    IfNeeded { stmt: Box<SStmt> },
    Returning { stmt: Box<SStmt>, items: Seq<SItem> },
}

// ---- views ----

pub open spec fn oev(o: Option<PExpr>) -> Option<SExpr> {
    match o {
        Some(e) => Some(ev(e)),
        None => None,
    }
}

impl View for OnConflict {
    type V = SOn;

    open spec fn view(&self) -> SOn {
        SOn {
            cols: names(self.cols@),
            act: match self.act {
                OnAct::Nothing => SOnAct::Nothing,
                OnAct::Update { sets, wher } => SOnAct::Update { sets: sets@.map_values(|x: SetItem| x@), wher: oev(wher) },
            },
        }
    }
}

pub open spec fn names(s: Seq<Vec<u8>>) -> Seq<Name> {
    s.map_values(|n: Vec<u8>| n@)
}

pub open spec fn exprs(s: Seq<PExpr>) -> Seq<SExpr> {
    s.map_values(|e: PExpr| ev(e))
}

impl View for Def {
    type V = SDef;

    open spec fn view(&self) -> SDef {
        SDef {
            lit: match self.lit {
                Lit::Null => Lit::Null,
                Lit::Bool(b) => Lit::Bool(b),
                Lit::Num(n) => Lit::Num(n),
                Lit::Neg(n) => Lit::Neg(n),
                Lit::Str(s) => Lit::Str(s@),
            },
            cons: items(self.cons@),
        }
    }
}

impl View for ColDef {
    type V = SColDef;

    open spec fn view(&self) -> SColDef {
        SColDef { name: self.name@, ty: self.ty, cons: items(self.cons@), def: match self.def {
            Some(d) => Some(d@),
            None => None,
        } }
    }
}

impl View for TabCon {
    type V = STabCon;

    open spec fn view(&self) -> STabCon {
        match *self {
            TabCon::PrimaryKey(ns) => STabCon::PrimaryKey(names(ns@)),
            TabCon::Unique(ns) => STabCon::Unique(names(ns@)),
            TabCon::Check(e) => STabCon::Check(ev(e)),
            TabCon::Refs(ns, f) => STabCon::Refs(names(ns@), f@),
        }
    }
}

impl View for ColRef {
    type V = SColRef;

    open spec fn view(&self) -> SColRef {
        SColRef { table: oname(self.table), name: self.name@ }
    }
}

impl View for Item {
    type V = SItem;

    open spec fn view(&self) -> SItem {
        SItem { e: ev(self.e), alias: oname(self.alias) }
    }
}

impl View for TableRef {
    type V = STableRef;

    open spec fn view(&self) -> STableRef {
        STableRef { table: self.table@, alias: oname(self.alias), with_as: self.with_as }
    }
}

impl View for JoinItem {
    type V = SJoinItem;

    open spec fn view(&self) -> SJoinItem {
        SJoinItem { kind: self.kind, t: self.t@, on: oev(self.on) }
    }
}

impl View for OrderItem {
    type V = SOrderItem;

    open spec fn view(&self) -> SOrderItem {
        SOrderItem { e: ev(self.e), dir: self.dir }
    }
}

impl View for SetItem {
    type V = SSetItem;

    open spec fn view(&self) -> SSetItem {
        SSetItem { name: self.name@, e: ev(self.e) }
    }
}

impl View for LimitC {
    type V = SLimitC;

    open spec fn view(&self) -> SLimitC {
        SLimitC { n: ev(self.n), off: oev(self.off) }
    }
}

impl View for Select {
    type V = SSelect;

    open spec fn view(&self) -> SSelect {
        SSelect {
            distinct: self.distinct,
            items: self.items@.map_values(|x: Item| x@),
            from: match self.from {
                Some(t) => Some(t@),
                None => None,
            },
            joins: self.joins@.map_values(|x: JoinItem| x@),
            wher: oev(self.wher),
            group: self.group@.map_values(|x: ColRef| x@),
            having: oev(self.having),
            order: self.order@.map_values(|x: OrderItem| x@),
            limit: match self.limit {
                Some(t) => Some(t@),
                None => None,
            },
        }
    }
}

impl View for Arm {
    type V = SArm;

    open spec fn view(&self) -> SArm {
        SArm { q: self.q@, all: self.all }
    }
}

impl View for Comp {
    type V = SComp;

    open spec fn view(&self) -> SComp {
        SComp {
            arms: self.arms@.map_values(|x: Arm| x@),
            q: self.q@,
            order: self.order@.map_values(|x: OrderItem| x@),
            limit: match self.limit {
                Some(t) => Some(t@),
                None => None,
            },
        }
    }
}

pub open spec fn subqv(s: SubQ) -> SSubQ
    decreases s,
{
    SSubQ { of: s.of, q: s.q@, subs: Seq::new(s.subs@.len(), |i: int| if 0 <= i < s.subs@.len() { subqv(s.subs[i]) } else { arbitrary() }) }
}

impl View for SubQ {
    type V = SSubQ;

    open spec fn view(&self) -> SSubQ {
        subqv(*self)
    }
}

pub open spec fn subqs(s: Seq<SubQ>) -> Seq<SSubQ> {
    s.map_values(|x: SubQ| x@)
}

pub proof fn lemma_subq(s: SubQ)
    ensures
        s@ == (SSubQ { of: s.of, q: s.q@, subs: subqs(s.subs@) }),
{
    assert(s@.subs =~= subqs(s.subs@));
}

impl View for Stmt {
    type V = SStmt;

    open spec fn view(&self) -> SStmt {
        stmtv(*self)
    }
}

/// It can say RETURNING.
pub open spec fn gives_back(s: SStmt) -> bool {
    s is Insert || s is InsertSelect || s is Upsert || s is Update || s is Delete
}

pub open spec fn stmtv(s: Stmt) -> SStmt
    decreases s,
{
    match s {
        Stmt::Create { name, cols, cons } => SStmt::Create {
            name: name@,
            cols: cols@.map_values(|x: ColDef| x@),
            cons: cons@.map_values(|x: TabCon| x@),
        },
        Stmt::Drop { name } => SStmt::Drop { name: name@ },
        Stmt::CreateIndex { name, table, cols, uniq } => SStmt::CreateIndex { name: name@, table: table@, cols: names(cols@), uniq },
        Stmt::DropIndex { name, table } => SStmt::DropIndex { name: name@, table: table@ },
        Stmt::AddColumn { table, word, col } => SStmt::AddColumn { table: table@, word, col: col@ },
        Stmt::Alter { table, act } => SStmt::Alter { table: table@, act: act@ },
        Stmt::Insert { table, cols, rows } => SStmt::Insert {
            table: table@,
            cols: names(cols@),
            rows: rows@.map_values(|r: Vec<PExpr>| exprs(r@)),
        },
        Stmt::InsertSelect { table, cols, q } => SStmt::InsertSelect { table: table@, cols: names(cols@), q: q@ },
        Stmt::Upsert { src, on } => SStmt::Upsert { src: Box::new(stmtv(*src)), on: on@ },
        Stmt::Select(s) => SStmt::Select(s@),
        Stmt::Update { table, sets, wher } => SStmt::Update {
            table: table@,
            sets: sets@.map_values(|x: SetItem| x@),
            wher: oev(wher),
        },
        Stmt::Delete { table, wher } => SStmt::Delete { table: table@, wher: oev(wher) },
        Stmt::Begin => SStmt::Begin,
        Stmt::Commit => SStmt::Commit,
        Stmt::Rollback => SStmt::Rollback,
        Stmt::With { subs, main } => SStmt::With { subs: subqs(subs@), main: Box::new(stmtv(*main)) },
        Stmt::IfNeeded { stmt: main } => SStmt::IfNeeded { stmt: Box::new(stmtv(*main)) },
        Stmt::Returning { stmt: main, items } => SStmt::Returning { stmt: Box::new(stmtv(*main)), items: items@.map_values(|x: Item| x@) },
    }
}

} // verus!
