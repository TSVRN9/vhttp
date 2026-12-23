//! What a statement means: `sem(stmt, params, db)` is its result and the database after it, or its error. This file and
//! `val`, `ast`, `grammar`, `lex` are the specification a user of the query layer relies on; `exec` is proved equal to it.
//!
//! Meaning is given in two steps, as in every SQL engine. `bind_*` resolves names, checks types and gives a query over
//! column numbers; `run_*` evaluates that. Everything is a function: row order without ORDER BY is primary-key order
//! (of the first table, then the second, ..), ORDER BY is stable, groups come in key order, and which error is reported is fixed.
use crate::ast::*;
#[cfg(verus_only)]
use crate::lex::number;
#[cfg(verus_only)]
use crate::sub::*;
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Structural, Clone, Copy, Debug)]
pub enum SqlErr {
    /// Not a statement of the grammar, or a call of a function that there is not.
    Syntax,
    NoSuchTable,
    TableExists,
    /// Two tables of a FROM clause go by the same name.
    DuplicateTable,
    NoSuchColumn,
    AmbiguousColumn,
    DuplicateColumn,
    /// A table needs exactly one PRIMARY KEY, and its columns stay.
    PrimaryKey,
    /// More than `MAX_COLS` columns in a table or in a group's row, or `MAX_JOIN` tables in a FROM clause, or `MAX_NAME` bytes in the
    /// name of a new table or index. Also a comparison that repeats its left operand inside such an operand, see `repeats`.
    TooMany,
    WrongType,
    /// A text that CAST cannot read as a value of the type.
    BadText,
    /// A VALUES row of the wrong length, or a subquery with more than one column, or with more than one row where a value should be.
    WrongCount,
    NoSuchParam,
    /// An integer outside 64 bits, in a literal or as a result; a negative LIMIT, OFFSET or length of a SUBSTR; a text made that is
    /// longer than `MAX_TEXT`.
    OutOfRange,
    DivisionByZero,
    /// NULL in a NOT NULL or primary-key column.
    NotNull,
    /// A row that a CHECK is false for; or a CHECK of a column that ALTER TABLE adds.
    Check,
    /// A row that would have no parent; or a table or column that ALTER or DROP cannot change because of a foreign key.
    ForeignKey,
    /// The primary key is there already.
    Unique,
    /// An aggregate in WHERE, ON, VALUES, SET, or another aggregate.
    Aggregate,
    /// A column that is neither in GROUP BY nor inside an aggregate, in a grouped query; or an ORDER BY key that a SELECT DISTINCT
    /// does not select.
    NotGrouped,
    /// BEGIN, COMMIT and ROLLBACK belong to the layer that owns transactions.
    TxnControl,
    /// The table has an index of that name.
    IndexExists,
    NoSuchIndex,
}

pub type Res<A> = Result<A, SqlErr>;

pub const MAX_COLS: usize = 1000;

pub const MAX_JOIN: usize = 64;

/// The names are in the keys of the map, which have a limit.
pub const MAX_NAME: usize = 64;

// ==== the database ====

pub ghost struct SCol {
    pub name: Name,
    pub ty: Ty,
    /// Set for primary-key columns too.
    pub not_null: bool,
    /// What INSERT takes for a column it does not name.
    pub default: SVal,
}

/// A secondary index: column numbers, most significant first. Its name is the table's own, as in MySQL. A UNIQUE one restricts the
/// rows (`uniq_rows`); no statement's meaning but that of CREATE INDEX and DROP INDEX has another use for indexes.
pub ghost struct SIndex {
    pub name: Name,
    pub cols: Seq<usize>,
    /// UNIQUE.
    pub uniq: bool,
}

/// FOREIGN KEY .. REFERENCES: `cols[k]` holds the `k`-th column of the primary key of `table`.
pub ghost struct SLink {
    pub table: Name,
    pub cols: Seq<usize>,
    pub act: FkAct,
}

pub ghost struct SSchema {
    pub cols: Seq<SCol>,
    /// The primary key: column numbers, most significant first.
    pub pk: Seq<usize>,
    /// In the order of their creation.
    pub idx: Seq<SIndex>,
    /// CHECK: no row makes one of these false.
    pub checks: Seq<SRExpr>,
    /// The foreign keys: those of the columns first, as written.
    pub links: Seq<SLink>,
    /// The tables with a foreign key to this one, each once: whom a DELETE has to ask.
    pub kids: Seq<Name>,
}

/// A table is its rows in primary-key order.
pub ghost struct STable {
    pub schema: SSchema,
    pub rows: Seq<SRow>,
}

pub type SDb = Map<Name, STable>;

pub open spec fn key_of(sc: SSchema, r: SRow) -> SRow {
    sc.pk.map_values(|i: usize| r[i as int])
}

pub open spec fn ty_of(v: SVal) -> Option<Ty> {
    match v {
        Val::Null => None,
        Val::Bool(_) => Some(Ty::Bool),
        Val::Int(_) => Some(Ty::Int),
        Val::Text(_) => Some(Ty::Text),
    }
}

pub open spec fn check_val(c: SCol, v: SVal) -> Res<()> {
    match ty_of(v) {
        None => if c.not_null {
            Err(SqlErr::NotNull)
        } else {
            Ok(())
        },
        Some(t) => if t == c.ty {
            Ok(())
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

/// The first column whose value the schema does not allow decides the error.
pub open spec fn check_row(cols: Seq<SCol>, r: SRow) -> Res<()>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Ok(())
    } else {
        match check_row(cols.drop_last(), r) {
            Ok(_) => check_val(cols.last(), r[cols.len() - 1]),
            e => e,
        }
    }
}

/// There is a list of values in `e`: only a subquery gives one.
pub open spec fn has_among(e: SRExpr) -> bool
    decreases e,
{
    match e {
        RExpr::Lit(_) | RExpr::Col(_) => false,
        RExpr::Among(_, _) => true,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) => has_among(*x),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => has_among(*l) || has_among(*r),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => has_among(*c) || has_among(*l) || has_among(*r),
    }
}

/// What a schema can hold: an expression over the table's `n` columns alone.
pub open spec fn check_wf(e: SRExpr, n: nat) -> bool {
    cols_below(e, n as int) && !has_among(e)
}

/// A CHECK is broken by a row that makes it false; one that it is NULL for passes. An error in it is the statement's.
pub open spec fn check_one(e: SRExpr, r: SRow) -> Res<()> {
    match eval(e, r) {
        Err(x) => Err(x),
        Ok(v) => if v == Val::<Seq<u8>>::Bool(false) {
            Err(SqlErr::Check)
        } else {
            Ok(())
        },
    }
}

/// The first CHECK that fails decides the error. (Opaque: else each proof about rows has `eval` in it.)
#[verifier::opaque]
pub open spec fn check_all(cs: Seq<SRExpr>, r: SRow) -> Res<()>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Ok(())
    } else {
        match check_all(cs.drop_last(), r) {
            Ok(_) => check_one(cs.last(), r),
            e => e,
        }
    }
}

/// What the schema says of a row alone: its columns, then the CHECKs.
pub open spec fn check_new(sc: SSchema, r: SRow) -> Res<()> {
    match check_row(sc.cols, r) {
        Err(e) => Err(e),
        Ok(_) => check_all(sc.checks, r),
    }
}

/// Each foreign key has columns, not too many, all below `n`.
pub open spec fn links_wf(ls: Seq<SLink>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < ls.len() ==> 0 < (#[trigger] ls[i]).cols.len() <= MAX_COLS
    &&& forall|i: int, k: int| 0 <= i < ls.len() && 0 <= k < ls[i].cols.len() ==> #[trigger] ls[i].cols[k] < n
}

/// Index names differ and are not too long, and each index has columns, not too many, all below `n`.
pub open spec fn idx_wf(idx: Seq<SIndex>, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < idx.len() ==> (#[trigger] idx[i]).name.len() <= MAX_NAME
    &&& forall|i: int, j: int| 0 <= i < j < idx.len() ==> (#[trigger] idx[i]).name != (#[trigger] idx[j]).name
    &&& forall|i: int| 0 <= i < idx.len() ==> 0 < (#[trigger] idx[i]).cols.len() <= MAX_COLS
    &&& forall|i: int, k: int| 0 <= i < idx.len() && 0 <= k < idx[i].cols.len() ==> #[trigger] idx[i].cols[k] < n
}

pub open spec fn schema_wf(sc: SSchema) -> bool {
    &&& 0 < sc.cols.len() <= MAX_COLS
    &&& 0 < sc.pk.len() <= sc.cols.len()
    &&& forall|i: int, j: int| 0 <= i < j < sc.cols.len() ==> (#[trigger] sc.cols[i]).name != (#[trigger] sc.cols[j]).name
    &&& forall|i: int, j: int| 0 <= i < j < sc.pk.len() ==> #[trigger] sc.pk[i] != #[trigger] sc.pk[j]
    &&& forall|i: int| 0 <= i < sc.pk.len() ==> (#[trigger] sc.pk[i]) < sc.cols.len() && sc.cols[sc.pk[i] as int].not_null
    &&& idx_wf(sc.idx, sc.cols.len())
    &&& links_wf(sc.links, sc.cols.len())
    &&& forall|i: int| 0 <= i < sc.checks.len() ==> check_wf(#[trigger] sc.checks[i], sc.cols.len())
}

pub open spec fn row_ok(sc: SSchema, r: SRow) -> bool {
    r.len() == sc.cols.len() && check_new(sc, r) is Ok
}

pub open spec fn sorted_rows(sc: SSchema, rs: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rs.len() ==> row_lt(key_of(sc, #[trigger] rs[i]), key_of(sc, #[trigger] rs[j]))
}

/// The indexed columns.
pub open spec fn ix_cols(x: SIndex, r: SRow) -> SRow {
    x.cols.map_values(|c: usize| r[c as int])
}

pub open spec fn has_null(v: SRow) -> bool {
    exists|i: int| 0 <= i < v.len() && #[trigger] v[i] == Val::<Seq<u8>>::Null
}

/// The index `x` is UNIQUE and forbids that a table has both rows. NULL is not equal to NULL, so a row with one clashes with none.
pub open spec fn clash(x: SIndex, a: SRow, b: SRow) -> bool {
    x.uniq && ix_cols(x, a) == ix_cols(x, b) && !has_null(ix_cols(x, a))
}

pub open spec fn uniq_rows(x: SIndex, rs: Seq<SRow>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rs.len() ==> !#[trigger] clash(x, rs[i], rs[j])
}

pub open spec fn all_uniq(idx: Seq<SIndex>, rs: Seq<SRow>) -> bool {
    forall|k: int| 0 <= k < idx.len() ==> uniq_rows(#[trigger] idx[k], rs)
}

/// What every database reachable by statements satisfies (proved: `exec::lemma_sem_wf`).
pub open spec fn table_wf(t: STable) -> bool {
    &&& schema_wf(t.schema)
    &&& forall|i: int| 0 <= i < t.rows.len() ==> row_ok(t.schema, #[trigger] t.rows[i])
    &&& sorted_rows(t.schema, t.rows)
    &&& all_uniq(t.schema.idx, t.rows)
}

#[verifier::opaque]
pub open spec fn db_wf(db: SDb) -> bool {
    forall|n: Name| #[trigger] db.dom().contains(n) ==> table_wf(db[n]) && n.len() <= MAX_NAME
}

// ==== expressions over a row ====

/// A resolved expression: columns by number, parameters and literals as values. `T` is a byte string, `S` a list of values: both
/// have a code type and a view type.
pub enum RExpr<T, S> {
    Lit(Val<T>),
    Col(usize),
    Not(Box<RExpr<T, S>>),
    Neg(Box<RExpr<T, S>>),
    IsNull(Box<RExpr<T, S>>),
    Bin(BinOp, Box<RExpr<T, S>>, Box<RExpr<T, S>>),
    /// The second if the first is true, else the third.
    If(Box<RExpr<T, S>>, Box<RExpr<T, S>>, Box<RExpr<T, S>>),
    /// The first if it is not NULL, else the second.
    Coalesce(Box<RExpr<T, S>>, Box<RExpr<T, S>>),
    Fun(Fun, Box<RExpr<T, S>>),
    Fun3(Fun3, Box<RExpr<T, S>>, Box<RExpr<T, S>>, Box<RExpr<T, S>>),
    /// `x IN` a list of values, see `among`.
    Among(Box<RExpr<T, S>>, S),
}

/// Functions of one argument: NULL for NULL.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Fun {
    Abs, Length, Lower, Upper, Trim, Ltrim, Rtrim,
    /// CAST, which takes a value of any type.
    ToText, ToInt, ToBool,
}

/// Functions of two or three arguments.
#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Fun3 {
    /// The characters of the first from the place that the second says, as many as the third says.
    Substr,
    /// The first with the third in place of the second.
    Replace,
    /// NULL if the first is equal to the second, else the first. The third is not used.
    NullIf,
}

/// The longest text that an expression makes: as long as a row can be.
pub const MAX_TEXT: usize = 0x4000_0000;

pub type SRExpr = RExpr<Seq<u8>, Seq<SVal>>;

pub open spec fn in_i64(i: int) -> Res<SVal> {
    if i64::MIN <= i <= i64::MAX {
        Ok(Val::Int(i as i64))
    } else {
        Err(SqlErr::OutOfRange)
    }
}

pub open spec fn abs(i: int) -> int {
    if i < 0 {
        -i
    } else {
        i
    }
}

/// Division rounds toward zero.
pub open spec fn tdiv(a: int, b: int) -> int {
    if (a < 0) == (b < 0) {
        abs(a) / abs(b)
    } else {
        -(abs(a) / abs(b))
    }
}

pub open spec fn is_arith(o: BinOp) -> bool {
    o is Add || o is Sub || o is Mul || o is Div || o is Rem
}

pub open spec fn arith(o: BinOp, a: int, b: int) -> Res<SVal> {
    match o {
        BinOp::Add => in_i64(a + b),
        BinOp::Sub => in_i64(a - b),
        BinOp::Mul => in_i64(a * b),
        _ => if b == 0 {
            Err(SqlErr::DivisionByZero)
        } else if o is Div {
            in_i64(tdiv(a, b))
        } else {
            in_i64(a - b * tdiv(a, b))
        },
    }
}

pub open spec fn cmp_holds(o: BinOp, c: Ordering) -> bool {
    match o {
        BinOp::Eq => c == Ordering::Equal,
        BinOp::Ne => c != Ordering::Equal,
        BinOp::Lt => c == Ordering::Less,
        BinOp::Le => c != Ordering::Greater,
        BinOp::Gt => c == Ordering::Greater,
        _ => c != Ordering::Less,
    }
}

/// A byte that goes on with a character of UTF-8.
pub open spec fn mid_char(b: u8) -> bool {
    0x80 <= b <= 0xbf
}

/// `t` without the rest of a character, whose first byte is off already.
pub open spec fn skip_rest(t: Seq<u8>) -> Seq<u8>
    decreases t.len(),
{
    if t.len() > 0 && mid_char(t[0]) {
        skip_rest(t.skip(1))
    } else {
        t
    }
}

/// `t LIKE p`: in `p`, `%` is any text, `_` one character, and any other byte itself.
pub open spec fn like(t: Seq<u8>, p: Seq<u8>) -> bool
    decreases p.len(), t.len(),
{
    if p.len() == 0 {
        t.len() == 0
    } else if p[0] == 37 {
        like(t, p.skip(1)) || (t.len() > 0 && like(t.skip(1), p))
    } else if t.len() == 0 {
        false
    } else if p[0] == 95 {
        like(skip_rest(t.skip(1)), p.skip(1))
    } else {
        t[0] == p[0] && like(t.skip(1), p.skip(1))
    }
}

/// The number of characters of a text in UTF-8.
pub open spec fn chars(t: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        chars(t.drop_last()) + if mid_char(t.last()) { 0nat } else { 1 }
    }
}

/// Only the letters of ASCII have a case.
pub open spec fn lower(b: u8) -> u8 {
    if 65 <= b <= 90 {
        (b + 32) as u8
    } else {
        b
    }
}

pub open spec fn upper(b: u8) -> u8 {
    if 97 <= b <= 122 {
        (b - 32) as u8
    } else {
        b
    }
}

/// Without the spaces at the start.
pub open spec fn ltrim(t: Seq<u8>) -> Seq<u8>
    decreases t.len(),
{
    if t.len() > 0 && t[0] == 32 {
        ltrim(t.skip(1))
    } else {
        t
    }
}

/// Without the spaces at the end.
pub open spec fn rtrim(t: Seq<u8>) -> Seq<u8>
    decreases t.len(),
{
    if t.len() > 0 && t.last() == 32 {
        rtrim(t.drop_last())
    } else {
        t
    }
}

/// An integer in decimal.
pub open spec fn signed(i: int) -> Seq<u8> {
    if i < 0 {
        seq![b'-'] + decimal((-i) as nat)
    } else {
        decimal(i as nat)
    }
}

/// Reads an integer: digits, perhaps with a sign before them and spaces around.
pub open spec fn read_int(t: Seq<u8>) -> Res<SVal> {
    let s = ltrim(rtrim(t));
    let sign = s.len() > 0 && (s[0] == b'-' || s[0] == b'+');
    let d = if sign { s.skip(1) } else { s };
    let (n, r) = number(0, d);
    if d.len() == 0 || r.len() > 0 {
        Err(SqlErr::BadText)
    } else {
        in_i64(if sign && s[0] == b'-' { -(n as int) } else { n as int })
    }
}

/// Reads a Boolean: `true`, `t` or `1`, `false`, `f` or `0`, in either case and perhaps with spaces around.
pub open spec fn read_bool(t: Seq<u8>) -> Res<SVal> {
    let s = ltrim(rtrim(t)).map_values(|b: u8| lower(b));
    if s == b"true"@ || s == b"t"@ || s == b"1"@ {
        Ok(Val::Bool(true))
    } else if s == b"false"@ || s == b"f"@ || s == b"0"@ {
        Ok(Val::Bool(false))
    } else {
        Err(SqlErr::BadText)
    }
}

/// CAST AS TEXT.
pub open spec fn to_text(a: SVal) -> SVal {
    match a {
        Val::Int(i) => Val::Text(signed(i as int)),
        Val::Bool(b) => Val::Text(if b { b"true"@ } else { b"false"@ }),
        _ => a,
    }
}

pub open spec fn to_int(a: SVal) -> Res<SVal> {
    match a {
        Val::Text(t) => read_int(t),
        Val::Bool(b) => Ok(Val::Int(if b { 1 } else { 0 })),
        _ => Ok(a),
    }
}

pub open spec fn to_bool(a: SVal) -> Res<SVal> {
    match a {
        Val::Text(t) => read_bool(t),
        Val::Int(i) => Ok(Val::Bool(i != 0)),
        _ => Ok(a),
    }
}

/// The characters whose places, from 1, are at least `a` and below `b`.
pub open spec fn char_range(t: Seq<u8>, a: int, b: int) -> Seq<u8>
    decreases t.len(),
{
    if t.len() == 0 {
        t
    } else if a <= chars(t) < b {
        char_range(t.drop_last(), a, b).push(t.last())
    } else {
        char_range(t.drop_last(), a, b)
    }
}

/// `t` with `b` for each `a`, from the left, none of which overlap.
pub open spec fn replaced(t: Seq<u8>, a: Seq<u8>, b: Seq<u8>) -> Seq<u8>
    decreases t.len(),
{
    if a.len() == 0 || t.len() < a.len() {
        t
    } else if t.take(a.len() as int) == a {
        b + replaced(t.skip(a.len() as int), a, b)
    } else {
        seq![t[0]] + replaced(t.skip(1), a, b)
    }
}

pub open spec fn text_or_long(t: Seq<u8>) -> Res<SVal> {
    if t.len() > MAX_TEXT {
        Err(SqlErr::OutOfRange)
    } else {
        Ok(Val::Text(t))
    }
}

pub open spec fn fun3_op(f: Fun3, a: SVal, b: SVal, c: SVal) -> Res<SVal> {
    if f is NullIf {
        Ok(if a == b { Val::Null } else { a })
    } else if a is Null || b is Null || c is Null {
        Ok(Val::Null)
    } else {
        match (f, a, b, c) {
            (Fun3::Substr, Val::Text(t), Val::Int(i), Val::Int(n)) => if n < 0 {
                Err(SqlErr::OutOfRange)
            } else if n == i64::MAX {
                // no length: to the end
                Ok(Val::Text(char_range(t, i as int, t.len() as int + 1)))
            } else {
                Ok(Val::Text(char_range(t, i as int, i + n)))
            },
            (Fun3::Replace, Val::Text(t), Val::Text(p), Val::Text(q)) => text_or_long(replaced(t, p, q)),
            _ => Err(SqlErr::WrongType),
        }
    }
}

pub open spec fn fun_op(f: Fun, a: SVal) -> Res<SVal> {
    match (f, a) {
        (_, Val::Null) => Ok(Val::Null),
        (Fun::Abs, Val::Int(i)) => in_i64(abs(i as int)),
        (Fun::Length, Val::Text(t)) => in_i64(chars(t) as int),
        (Fun::Lower, Val::Text(t)) => Ok(Val::Text(t.map_values(|b: u8| lower(b)))),
        (Fun::Trim, Val::Text(t)) => Ok(Val::Text(ltrim(rtrim(t)))),
        (Fun::Ltrim, Val::Text(t)) => Ok(Val::Text(ltrim(t))),
        (Fun::Rtrim, Val::Text(t)) => Ok(Val::Text(rtrim(t))),
        (Fun::ToText, a) => Ok(to_text(a)),
        (Fun::ToInt, a) => to_int(a),
        (Fun::ToBool, a) => to_bool(a),
        (Fun::Upper, Val::Text(t)) => Ok(Val::Text(t.map_values(|b: u8| upper(b)))),
        _ => Err(SqlErr::WrongType),
    }
}

/// Comparison and arithmetic. A NULL operand gives NULL.
pub open spec fn strict_op(o: BinOp, a: SVal, b: SVal) -> Res<SVal> {
    if a is Null || b is Null {
        Ok(Val::Null)
    } else if is_arith(o) {
        match (a, b) {
            (Val::Int(x), Val::Int(y)) => arith(o, x as int, y as int),
            _ => Err(SqlErr::WrongType),
        }
    } else if o is Like {
        match (a, b) {
            (Val::Text(t), Val::Text(p)) => Ok(Val::Bool(like(t, p))),
            _ => Err(SqlErr::WrongType),
        }
    } else if o is Cat {
        match (a, b) {
            (Val::Text(t), Val::Text(p)) => text_or_long(t + p),
            _ => Err(SqlErr::WrongType),
        }
    } else if ty_of(a) == ty_of(b) {
        Ok(Val::Bool(cmp_holds(o, val_cmp(a, b))))
    } else {
        Err(SqlErr::WrongType)
    }
}

/// AND (`stop` is false) and OR (`stop` is true): `stop` on either side decides, whatever the other side is, an error
/// included. So the order of conjuncts never matters.
pub open spec fn logic_op(stop: bool, a: Res<SVal>, b: Res<SVal>) -> Res<SVal> {
    if a == Ok::<SVal, SqlErr>(Val::Bool(stop)) || b == Ok::<SVal, SqlErr>(Val::Bool(stop)) {
        Ok(Val::Bool(stop))
    } else {
        match (a, b) {
            (Err(e), _) => Err(e),
            (_, Err(e)) => Err(e),
            (Ok(x), Ok(y)) => if (x is Null || x is Bool) && (y is Null || y is Bool) {
                if x is Null || y is Null {
                    Ok(Val::Null)
                } else {
                    Ok(Val::Bool(!stop))
                }
            } else {
                Err(SqlErr::WrongType)
            },
        }
    }
}

pub open spec fn bin_op(o: BinOp, a: Res<SVal>, b: Res<SVal>) -> Res<SVal> {
    if o is And {
        logic_op(false, a, b)
    } else if o is Or {
        logic_op(true, a, b)
    } else {
        match (a, b) {
            (Err(e), _) => Err(e),
            (_, Err(e)) => Err(e),
            (Ok(x), Ok(y)) => strict_op(o, x, y),
        }
    }
}

pub open spec fn not_op(a: SVal) -> Res<SVal> {
    match a {
        Val::Null => Ok(Val::Null),
        Val::Bool(b) => Ok(Val::Bool(!b)),
        _ => Err(SqlErr::WrongType),
    }
}

pub open spec fn neg_op(a: SVal) -> Res<SVal> {
    match a {
        Val::Null => Ok(Val::Null),
        Val::Int(i) => in_i64(-(i as int)),
        _ => Err(SqlErr::WrongType),
    }
}

/// `x IN` the values `vs`: TRUE if it equals one; or else, if there is one, NULL if `x` or one of them is; or else FALSE.
pub open spec fn among(x: SVal, vs: Seq<SVal>) -> SVal {
    if vs.len() == 0 {
        Val::Bool(false)
    } else if x is Null {
        Val::Null
    } else if vs.contains(x) {
        Val::Bool(true)
    } else if vs.contains(Val::Null) {
        Val::Null
    } else {
        Val::Bool(false)
    }
}

pub open spec fn eval(e: SRExpr, row: SRow) -> Res<SVal>
    decreases e,
{
    match e {
        RExpr::Lit(v) => Ok(v),
        RExpr::Col(i) => if i < row.len() {
            Ok(row[i as int])
        } else {
            Err(SqlErr::NoSuchColumn)
        },
        RExpr::Not(x) => match eval(*x, row) {
            Ok(v) => not_op(v),
            Err(e) => Err(e),
        },
        RExpr::Neg(x) => match eval(*x, row) {
            Ok(v) => neg_op(v),
            Err(e) => Err(e),
        },
        RExpr::IsNull(x) => match eval(*x, row) {
            Ok(v) => Ok(Val::Bool(v is Null)),
            Err(e) => Err(e),
        },
        RExpr::Bin(o, l, r) => bin_op(o, eval(*l, row), eval(*r, row)),
        RExpr::If(c, a, b) => match eval(*c, row) {
            Err(e) => Err(e),
            Ok(Val::Bool(true)) => eval(*a, row),
            Ok(Val::Bool(false)) | Ok(Val::Null) => eval(*b, row),
            Ok(_) => Err(SqlErr::WrongType),
        },
        RExpr::Coalesce(a, b) => match eval(*a, row) {
            Ok(Val::Null) => eval(*b, row),
            r => r,
        },
        RExpr::Fun(f, x) => match eval(*x, row) {
            Ok(v) => fun_op(f, v),
            Err(e) => Err(e),
        },
        RExpr::Fun3(f, a, b, c) => match (eval(*a, row), eval(*b, row), eval(*c, row)) {
            (Err(e), _, _) => Err(e),
            (_, Err(e), _) => Err(e),
            (_, _, Err(e)) => Err(e),
            (Ok(a), Ok(b), Ok(c)) => fun3_op(f, a, b, c),
        },
        RExpr::Among(x, vs) => match eval(*x, row) {
            Ok(v) => Ok(among(v, vs)),
            Err(e) => Err(e),
        },
    }
}

/// Two conditions, both of which must hold: one that does not settles it, even if the other cannot be computed.
pub open spec fn both(a: Res<bool>, b: Res<bool>) -> Res<bool> {
    if a == Ok::<bool, SqlErr>(false) || b == Ok::<bool, SqlErr>(false) {
        Ok(false)
    } else {
        match (a, b) {
            (Err(e), _) => Err(e),
            (_, Err(e)) => Err(e),
            _ => Ok(true),
        }
    }
}

/// Is the condition true? NULL is not. The conjuncts of a condition count one by one (as in PostgreSQL's list of quals): a row
/// is out as soon as one of them is false or NULL. So a scan may skip rows that one conjunct excludes, those with a NULL included.
pub open spec fn holds(e: SRExpr, row: SRow) -> Res<bool>
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::And, l, r) => both(holds(*l, row), holds(*r, row)),
        _ => match eval(e, row) {
            Ok(Val::Bool(b)) => Ok(b),
            Ok(Val::Null) => Ok(false),
            Ok(_) => Err(SqlErr::WrongType),
            Err(e) => Err(e),
        },
    }
}

/// All of `es` on one row; the first error decides.
pub open spec fn eval_all(es: Seq<SRExpr>, row: SRow) -> Res<SRow>
    decreases es.len(),
{
    if es.len() == 0 {
        Ok(Seq::empty())
    } else {
        match eval_all(es.drop_last(), row) {
            Err(e) => Err(e),
            Ok(s) => match eval(es.last(), row) {
                Err(e) => Err(e),
                Ok(v) => Ok(s.push(v)),
            },
        }
    }
}

// ==== filter and project ====

/// Keep the rows where `pred` holds, compute `out` on each, and stop once `cap` rows are kept.
pub ghost struct SStage {
    pub pred: SRExpr,
    pub out: Seq<SRExpr>,
    pub cap: Option<nat>,
}

/// The rows kept so far, or the first error.
pub type Acc = Res<Seq<SRow>>;

pub open spec fn full(q: SStage, acc: Acc) -> bool {
    match acc {
        Err(_) => true,
        Ok(s) => q.cap matches Some(n) && s.len() >= n,
    }
}

pub open spec fn step(q: SStage, acc: Acc, row: SRow) -> Acc {
    if full(q, acc) {
        acc
    } else {
        match holds(q.pred, row) {
            Err(e) => Err(e),
            Ok(false) => acc,
            Ok(true) => match eval_all(q.out, row) {
                Err(e) => Err(e),
                Ok(o) => Ok(acc->Ok_0.push(o)),
            },
        }
    }
}

pub open spec fn steps(q: SStage, acc: Acc, src: Seq<SRow>) -> Acc
    decreases src.len(),
{
    if src.len() == 0 {
        acc
    } else {
        steps(q, step(q, acc, src[0]), src.skip(1))
    }
}

pub open spec fn collect(q: SStage, src: Seq<SRow>) -> Acc {
    steps(q, Ok(Seq::empty()), src)
}

/// `row` followed by one row of each table in turn, the first table varying slowest.
pub open spec fn cross(row: SRow, tabs: Seq<Seq<SRow>>) -> Seq<SRow>
    decreases tabs.len(), 1nat, 0nat,
{
    if tabs.len() == 0 {
        seq![row]
    } else {
        cross_rows(row, tabs[0], tabs)
    }
}

/// `cross`, with only the rows `rs` of the first table.
pub open spec fn cross_rows(row: SRow, rs: Seq<SRow>, tabs: Seq<Seq<SRow>>) -> Seq<SRow>
    decreases tabs.len(), 0nat, rs.len(),
{
    if tabs.len() == 0 || rs.len() == 0 {
        Seq::empty()
    } else {
        cross(row + rs[0], tabs.skip(1)) + cross_rows(row, rs.skip(1), tabs)
    }
}

// ==== sorting ====

/// Compares the first `desc.len()` columns, those with a true flag in reverse.
pub open spec fn order_cmp(a: SRow, b: SRow, desc: Seq<bool>) -> Ordering
    decreases desc.len(),
{
    if desc.len() == 0 {
        Ordering::Equal
    } else {
        let c = val_cmp(a[0], b[0]);
        if c == Ordering::Equal {
            order_cmp(a.skip(1), b.skip(1), desc.skip(1))
        } else if desc[0] {
            flip(c)
        } else {
            c
        }
    }
}

/// `x` into the sorted `s`, after the rows equal to it.
pub open spec fn insert_row(s: Seq<SRow>, x: SRow, desc: Seq<bool>) -> Seq<SRow>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![x]
    } else if order_cmp(s.last(), x, desc) != Ordering::Greater {
        s.push(x)
    } else {
        insert_row(s.drop_last(), x, desc).push(s.last())
    }
}

/// Stable sort. (`sort::lemma_sort` proves that it is an ordered permutation.)
pub open spec fn sort(s: Seq<SRow>, desc: Seq<bool>) -> Seq<SRow>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else {
        insert_row(sort(s.drop_last(), desc), s.last(), desc)
    }
}

// ==== aggregates ====

/// The number of values that are not NULL.
pub open spec fn count(vs: Seq<SVal>) -> nat
    decreases vs.len(),
{
    if vs.len() == 0 {
        0
    } else {
        count(vs.drop_last()) + if vs.last() is Null { 0nat } else { 1nat }
    }
}

pub open spec fn sum(vs: Seq<SVal>) -> int
    decreases vs.len(),
{
    if vs.len() == 0 {
        0
    } else {
        sum(vs.drop_last()) + match vs.last() {
            Val::Int(i) => i as int,
            _ => 0,
        }
    }
}

/// The value that comes first (`Less`) or last (`Greater`), NULL left out; NULL when there is none.
pub open spec fn best(vs: Seq<SVal>, want: Ordering) -> SVal
    decreases vs.len(),
{
    if vs.len() == 0 {
        Val::Null
    } else {
        let b = best(vs.drop_last(), want);
        let v = vs.last();
        if v is Null {
            b
        } else if b is Null || val_cmp(v, b) == want {
            v
        } else {
            b
        }
    }
}

/// The different values, NULL left out, each where it comes first.
pub open spec fn uniques(vs: Seq<SVal>) -> Seq<SVal>
    decreases vs.len(),
{
    if vs.len() == 0 {
        vs
    } else {
        let u = uniques(vs.drop_last());
        if vs.last() is Null || vs.drop_last().contains(vs.last()) {
            u
        } else {
            u.push(vs.last())
        }
    }
}

/// COUNT, SUM and AVG of `n` numbers, which are `total` together. AVG rounds toward zero, as `/` does; the total need not fit for it.
pub open spec fn of_total(f: AggFn, n: nat, total: int) -> Res<SVal> {
    match f {
        AggFn::Count | AggFn::CountDistinct => in_i64(n as int),
        _ => if n == 0 {
            Ok(Val::Null)
        } else if f is Sum || f is SumDistinct {
            in_i64(total)
        } else {
            in_i64(tdiv(total, n as int))
        },
    }
}

/// SUM, AVG, MIN and MAX of no value but NULLs are NULL; COUNT is 0. SUM fails only when the total itself does not fit.
pub open spec fn aggregate(f: AggFn, vs: Seq<SVal>) -> Res<SVal> {
    match f {
        AggFn::Min => Ok(best(vs, Ordering::Less)),
        AggFn::Max => Ok(best(vs, Ordering::Greater)),
        AggFn::Count | AggFn::Sum | AggFn::Avg => of_total(f, count(vs), sum(vs)),
        AggFn::CountDistinct | AggFn::SumDistinct | AggFn::AvgDistinct => of_total(f, count(uniques(vs)), sum(uniques(vs))),
    }
}

pub open spec fn column(rs: Seq<SRow>, i: int) -> Seq<SVal> {
    rs.map_values(|r: SRow| r[i])
}

/// `fns[i]` over column `ng + i`, after the group's key `key`.
pub open spec fn agg_cols(key: SRow, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>) -> Res<SRow>
    decreases fns.len(),
{
    if fns.len() == 0 {
        Ok(key)
    } else {
        match agg_cols(key, rs, ng, fns.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match aggregate(fns.last(), column(rs, ng + fns.len() - 1)) {
                Err(e) => Err(e),
                Ok(v) => Ok(s.push(v)),
            },
        }
    }
}

/// How many rows from the front share the first `ng` columns of `key`.
pub open spec fn run_len(rs: Seq<SRow>, key: SRow, ng: int) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 || rs[0].take(ng) != key {
        0
    } else {
        1 + run_len(rs.skip(1), key, ng)
    }
}

pub proof fn lemma_run_len(rs: Seq<SRow>, key: SRow, ng: int)
    ensures
        run_len(rs, key, ng) <= rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_run_len(rs.skip(1), key, ng);
    }
}

#[via_fn]
proof fn groups_shrink(acc: Seq<SRow>, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>) {
    if rs.len() > 0 {
        lemma_run_len(rs.skip(1), rs[0].take(ng), ng);
    }
}

/// One row per run of rows with the same first `ng` columns: those columns, then the aggregates of the others.
pub open spec fn groups(acc: Seq<SRow>, rs: Seq<SRow>, ng: int, fns: Seq<AggFn>) -> Acc
    decreases rs.len(),
    via groups_shrink
{
    if rs.len() == 0 {
        Ok(acc)
    } else {
        let key = rs[0].take(ng);
        let n = 1 + run_len(rs.skip(1), key, ng);
        match agg_cols(key, rs.take(n as int), ng, fns) {
            Err(e) => Err(e),
            Ok(r) => groups(acc.push(r), rs.skip(n as int), ng, fns),
        }
    }
}

/// Without GROUP BY all rows are one group, even when there is none.
pub open spec fn group_rows(rs: Seq<SRow>, ng: int, fns: Seq<AggFn>) -> Acc {
    if ng == 0 {
        match agg_cols(Seq::empty(), rs, 0, fns) {
            Err(e) => Err(e),
            Ok(r) => Ok(seq![r]),
        }
    } else {
        groups(Seq::empty(), sort(rs, Seq::new(ng as nat, |i: int| false)), ng, fns)
    }
}

// ==== name resolution and types ====

/// A column in scope: the name its table goes by, and the column.
pub ghost struct SScopeCol {
    pub table: Name,
    pub col: SCol,
}

pub type Scope = Seq<SScopeCol>;

pub open spec fn col_matches(c: SScopeCol, q: Option<Name>, n: Name) -> bool {
    c.col.name == n && (q matches Some(t) ==> c.table == t)
}

/// The first column from `i` on that the name can mean.
pub open spec fn find_col(sc: Scope, q: Option<Name>, n: Name, i: int) -> Option<int>
    decreases sc.len() - i,
{
    if i < 0 || i >= sc.len() {
        None
    } else if col_matches(sc[i], q, n) {
        Some(i)
    } else {
        find_col(sc, q, n, i + 1)
    }
}

pub open spec fn resolve(sc: Scope, q: Option<Name>, n: Name) -> Res<int> {
    match find_col(sc, q, n, 0) {
        None => Err(SqlErr::NoSuchColumn),
        Some(i) => if find_col(sc, q, n, i + 1) is Some {
            Err(SqlErr::AmbiguousColumn)
        } else {
            Ok(i)
        },
    }
}

/// The place of `x` in `s`, or its length.
pub open spec fn pos_of(s: Seq<usize>, x: usize) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s[0] == x {
        0
    } else {
        1 + pos_of(s.skip(1), x)
    }
}

/// An aggregate found while binding: the function, and its argument over a source row.
pub ghost struct SAgg {
    pub f: AggFn,
    pub arg: SRExpr,
}

/// The type of an expression; `None` is the type of NULL, which goes with every type.
pub type OTy = Option<Ty>;

/// What is known of a subquery before the query that it is in runs.
pub ghost enum SSub {
    /// It was run: the number of its columns, the type of the first, and the values of that, in order.
    Known { width: nat, ty: OTy, vals: Seq<SVal> },
    /// It names a column of a query around it, so it is run for each row of that; its own subqueries.
    Each { of: Use, q: SComp, subs: Seq<SSub> },
}

/// A row of a query around this one, and what its columns are called.
pub ghost struct SLevel {
    pub scope: Scope,
    pub row: SRow,
}

/// Where the value of a subquery that is run for each row stands in that row, and its type.
pub type Hidden = Option<(usize, OTy)>;

/// What a query is run with: the parameters, its subqueries, and the rows around it, the nearest last.
pub ghost struct SArgs {
    pub params: Seq<SVal>,
    pub subs: Seq<SSub>,
    pub outer: Seq<SLevel>,
}

/// The arguments of a query without a row around it.
pub open spec fn top_args(params: Seq<SVal>, subs: Seq<SSub>) -> SArgs {
    SArgs { params, subs, outer: Seq::empty() }
}

pub open spec fn no_subs(params: Seq<SVal>) -> SArgs {
    top_args(params, Seq::empty())
}

/// What a name can mean, and where. In a grouped query (`group` is the GROUP BY columns) an expression is over the group's
/// row: the group columns, then the aggregates in the order they are found.
pub ghost struct Cx {
    pub scope: Scope,
    pub args: SArgs,
    pub group: Option<Seq<usize>>,
    /// The hidden columns, one entry for each subquery; empty where they cannot be used.
    pub cols: Seq<Hidden>,
}

pub open spec fn fits(t: OTy, want: Ty) -> bool {
    t is None || t == Some(want)
}

pub open spec fn same_ty(a: OTy, b: OTy) -> bool {
    a is None || b is None || a == b
}

pub ghost struct Bound {
    pub e: SRExpr,
    pub ty: OTy,
    pub aggs: Seq<SAgg>,
}

pub open spec fn b_lit(v: SVal, aggs: Seq<SAgg>) -> Res<Bound> {
    Ok(Bound { e: RExpr::Lit(v), ty: ty_of(v), aggs })
}

pub open spec fn bin_ty(o: BinOp, a: OTy, b: OTy) -> Res<Ty> {
    if o is And || o is Or {
        if fits(a, Ty::Bool) && fits(b, Ty::Bool) {
            Ok(Ty::Bool)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if is_arith(o) {
        if fits(a, Ty::Int) && fits(b, Ty::Int) {
            Ok(Ty::Int)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if o is Like {
        if fits(a, Ty::Text) && fits(b, Ty::Text) {
            Ok(Ty::Bool)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if o is Cat {
        if fits(a, Ty::Text) && fits(b, Ty::Text) {
            Ok(Ty::Text)
        } else {
            Err(SqlErr::WrongType)
        }
    } else if is_sep(o) {
        Err(SqlErr::Syntax)
    } else if same_ty(a, b) {
        Ok(Ty::Bool)
    } else {
        Err(SqlErr::WrongType)
    }
}

/// No operator: it stands where it separates something, or the text is no statement.
pub open spec fn is_sep(o: BinOp) -> bool {
    o is Comma || o is As || o is Then || o is When || o is Else
}

pub open spec fn b_bin(o: BinOp, a: Bound, b: Bound) -> Res<Bound> {
    match bin_ty(o, a.ty, b.ty) {
        Err(e) => Err(e),
        Ok(t) => Ok(Bound { e: RExpr::Bin(o, Box::new(a.e), Box::new(b.e)), ty: Some(t), aggs: b.aggs }),
    }
}

/// The `k`-th subquery, used as `u`: its value, or the hidden column that has it.
pub open spec fn b_sub(u: Use, k: u64, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound> {
    if k >= cx.args.subs.len() {
        Err(SqlErr::Syntax)
    } else {
        match cx.args.subs[k as int] {
            SSub::Known { width, ty, vals } => match u {
                Use::Exists => b_lit(Val::Bool(vals.len() > 0), aggs),
                Use::Value => if width != 1 || vals.len() > 1 {
                    Err(SqlErr::WrongCount)
                } else {
                    Ok(Bound { e: RExpr::Lit(if vals.len() == 0 { Val::Null } else { vals[0] }), ty, aggs })
                },
                Use::List => Err(SqlErr::Syntax),
            },
            SSub::Each { .. } => if k >= cx.cols.len() {
                Err(SqlErr::NoSuchColumn)
            } else {
                match cx.cols[k as int] {
                    None => Err(SqlErr::NoSuchColumn),
                    Some((at, ty)) => if cx.group is Some {
                        Err(SqlErr::NotGrouped)
                    } else {
                        Ok(Bound { e: RExpr::Col(at), ty, aggs })
                    },
                }
            },
        }
    }
}

/// The column `n`, or `q.n`, of a query around this one, and its value: the nearest that has one.
pub open spec fn outer_col(o: Seq<SLevel>, q: Option<Name>, n: Name) -> Res<(SVal, Ty)>
    decreases o.len(),
{
    if o.len() == 0 {
        Err(SqlErr::NoSuchColumn)
    } else {
        let l = o.last();
        match resolve(l.scope, q, n) {
            Ok(i) => Ok((if i < l.row.len() { l.row[i] } else { Val::Null }, l.scope[i].col.ty)),
            Err(SqlErr::NoSuchColumn) => outer_col(o.drop_last(), q, n),
            Err(e) => Err(e),
        }
    }
}

pub open spec fn b_outer(o: Seq<SLevel>, q: Option<Name>, n: Name, aggs: Seq<SAgg>) -> Res<Bound> {
    match outer_col(o, q, n) {
        Err(e) => Err(e),
        Ok((v, ty)) => Ok(Bound { e: RExpr::Lit(v), ty: Some(ty), aggs }),
    }
}

/// `x IN` the `k`-th subquery.
pub open spec fn b_among(x: Bound, k: u64, args: SArgs) -> Res<Bound> {
    if k >= args.subs.len() {
        Err(SqlErr::Syntax)
    } else {
        match args.subs[k as int] {
            SSub::Known { width, ty, vals } => if width != 1 {
                Err(SqlErr::WrongCount)
            } else if !same_ty(x.ty, ty) {
                Err(SqlErr::WrongType)
            } else {
                Ok(Bound { e: RExpr::Among(Box::new(x.e), vals), ty: Some(Ty::Bool), aggs: x.aggs })
            },
            SSub::Each { .. } => Err(SqlErr::NoSuchColumn),
        }
    }
}

pub open spec fn b_not(not: bool, e: SRExpr) -> SRExpr {
    if not {
        RExpr::Not(Box::new(e))
    } else {
        e
    }
}

/// Holds an IN, a BETWEEN or a `CASE e WHEN`. They compare one operand several times, and stand for an expression that has it as
/// often. None can be in the operand of another, so that this expression does not get much longer than the text.
pub open spec fn repeats(e: SExpr) -> bool
    decreases e,
{
    match e {
        Expr::In(_, _, _) | Expr::Between(_, _, _, _) => true,
        Expr::Case(b, x) => b || repeats(*x),
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Call(_, x) => repeats(*x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) => repeats(*l) || repeats(*r),
        _ => false,
    }
}

pub open spec fn fun_of(f: Name) -> Option<Fun> {
    if f == b"abs"@ {
        Some(Fun::Abs)
    } else if f == b"length"@ {
        Some(Fun::Length)
    } else if f == b"lower"@ {
        Some(Fun::Lower)
    } else if f == b"upper"@ {
        Some(Fun::Upper)
    } else if f == b"trim"@ {
        Some(Fun::Trim)
    } else if f == b"ltrim"@ {
        Some(Fun::Ltrim)
    } else if f == b"rtrim"@ {
        Some(Fun::Rtrim)
    } else {
        None
    }
}

pub open spec fn fun3_of(f: Name) -> Option<Fun3> {
    if f == b"substr"@ || f == b"substring"@ {
        Some(Fun3::Substr)
    } else if f == b"replace"@ {
        Some(Fun3::Replace)
    } else if f == b"nullif"@ {
        Some(Fun3::NullIf)
    } else {
        None
    }
}

/// What stands for the third argument when it is not there, if it need not be.
pub open spec fn may_lack(f: Fun3) -> Option<SVal> {
    match f {
        Fun3::Substr => Some(Val::Int(i64::MAX)),
        Fun3::Replace => None,
        Fun3::NullIf => Some(Val::Null),
    }
}

/// The type of the argument and that of the result.
pub open spec fn fun_ty(f: Fun) -> (Ty, Ty) {
    match f {
        Fun::Abs => (Ty::Int, Ty::Int),
        Fun::Length => (Ty::Text, Ty::Int),
        _ => (Ty::Text, Ty::Text),
    }
}

pub open spec fn b_fun(f: Fun, b: Bound) -> Res<Bound> {
    if fits(b.ty, fun_ty(f).0) {
        Ok(Bound { e: RExpr::Fun(f, Box::new(b.e)), ty: Some(fun_ty(f).1), aggs: b.aggs })
    } else {
        Err(SqlErr::WrongType)
    }
}

/// `CAST(b AS ty)`: from any type to any.
pub open spec fn b_cast(b: Bound, ty: Ty) -> Bound {
    let f = match ty {
        Ty::Text => Fun::ToText,
        Ty::Int => Fun::ToInt,
        Ty::Bool => Fun::ToBool,
    };
    Bound { e: RExpr::Fun(f, Box::new(b.e)), ty: Some(ty), aggs: b.aggs }
}

pub open spec fn b_fun3(f: Fun3, a: Bound, b: Bound, c: Bound) -> Res<Bound> {
    let ty = match f {
        Fun3::Substr => if fits(a.ty, Ty::Text) && fits(b.ty, Ty::Int) && fits(c.ty, Ty::Int) {
            Ok(Some(Ty::Text))
        } else {
            Err(SqlErr::WrongType)
        },
        Fun3::Replace => if fits(a.ty, Ty::Text) && fits(b.ty, Ty::Text) && fits(c.ty, Ty::Text) {
            Ok(Some(Ty::Text))
        } else {
            Err(SqlErr::WrongType)
        },
        Fun3::NullIf => if same_ty(a.ty, b.ty) {
            Ok(if a.ty is None { b.ty } else { a.ty })
        } else {
            Err(SqlErr::WrongType)
        },
    };
    match ty {
        Err(e) => Err(e),
        Ok(ty) => Ok(Bound { e: RExpr::Fun3(f, Box::new(a.e), Box::new(b.e), Box::new(c.e)), ty, aggs: c.aggs }),
    }
}

/// The common type of two values, one of which is the result.
pub open spec fn b_coalesce(a: Bound, b: Bound) -> Res<Bound> {
    if same_ty(a.ty, b.ty) {
        Ok(Bound { e: RExpr::Coalesce(Box::new(a.e), Box::new(b.e)), ty: if a.ty is None { b.ty } else { a.ty }, aggs: b.aggs })
    } else {
        Err(SqlErr::WrongType)
    }
}

/// `c` if there is no `x`, else `x = c`.
pub open spec fn b_when(x: Option<(SRExpr, OTy)>, c: Bound) -> Res<Bound> {
    match x {
        Some((e, ty)) => b_bin(BinOp::Eq, Bound { e, ty, aggs: c.aggs }, c),
        None => if fits(c.ty, Ty::Bool) {
            Ok(c)
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

pub open spec fn b_if(c: SRExpr, v: Bound, els: Bound) -> Res<Bound> {
    if same_ty(v.ty, els.ty) {
        Ok(
            Bound {
                e: RExpr::If(Box::new(c), Box::new(v.e), Box::new(els.e)),
                ty: if v.ty is None { els.ty } else { v.ty },
                aggs: v.aggs,
            },
        )
    } else {
        Err(SqlErr::WrongType)
    }
}

/// What stands between CASE and the first WHEN: the left end of the body.
pub open spec fn case_of(b: SExpr) -> SExpr
    decreases b,
{
    match b {
        Expr::Bin(BinOp::When, l, _) => case_of(*l),
        _ => b,
    }
}

pub open spec fn agg_ty(f: AggFn, arg: OTy) -> Res<OTy> {
    match f {
        AggFn::Count | AggFn::CountDistinct => Ok(Some(Ty::Int)),
        AggFn::Sum | AggFn::SumDistinct | AggFn::Avg | AggFn::AvgDistinct => if fits(arg, Ty::Int) {
            Ok(Some(Ty::Int))
        } else {
            Err(SqlErr::WrongType)
        },
        _ => Ok(arg),
    }
}

/// Adds the aggregate, and refers to its column of the group's row.
pub open spec fn b_agg(cx: Cx, f: AggFn, arg: SRExpr, ty: OTy, aggs: Seq<SAgg>) -> Res<Bound> {
    match cx.group {
        None => Err(SqlErr::Aggregate),
        Some(g) => if g.len() + aggs.len() >= MAX_COLS {
            Err(SqlErr::TooMany)
        } else {
            Ok(Bound { e: RExpr::Col((g.len() + aggs.len()) as usize), ty, aggs: aggs.push(SAgg { f, arg }) })
        },
    }
}

pub proof fn lemma_case_of(b: SExpr)
    ensures
        case_of(b) == b || is_smaller_than(case_of(b), b),
    decreases b,
{
    if let Expr::Bin(BinOp::When, l, _) = b {
        lemma_case_of(*l);
    }
}

#[via_fn]
proof fn bind_smaller(e: SExpr, cx: Cx, aggs: Seq<SAgg>) {
    if let Expr::Case(_, b) = e {
        lemma_case_of(*b);
        if let Expr::Bin(BinOp::Else, l, _) = *b {
            lemma_case_of(*l);
        }
    }
}

/// Binds `e`; `aggs` are the aggregates found before.
pub open spec fn bind(e: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases e, 0int via bind_smaller
{
    match e {
        Expr::Num(n) => if n <= i64::MAX {
            b_lit(Val::Int(n as i64), aggs)
        } else {
            Err(SqlErr::OutOfRange)
        },
        Expr::Str(t) => b_lit(Val::Text(t), aggs),
        Expr::Null => b_lit(Val::Null, aggs),
        Expr::Bool(b) => b_lit(Val::Bool(b), aggs),
        Expr::Type(_) => Err(SqlErr::Syntax),
        Expr::Param(n) => if 1 <= n <= cx.args.params.len() {
            b_lit(cx.args.params[n - 1], aggs)
        } else {
            Err(SqlErr::NoSuchParam)
        },
        Expr::Sub(u, k) => b_sub(u, k, cx, aggs),
        Expr::Col(q, c) => match resolve(cx.scope, q, c) {
            Err(SqlErr::NoSuchColumn) => b_outer(cx.args.outer, q, c, aggs),
            Err(e) => Err(e),
            Ok(i) => match cx.group {
                None => Ok(Bound { e: RExpr::Col(i as usize), ty: Some(cx.scope[i].col.ty), aggs }),
                Some(g) => if pos_of(g, i as usize) < g.len() {
                    Ok(Bound { e: RExpr::Col(pos_of(g, i as usize) as usize), ty: Some(cx.scope[i].col.ty), aggs })
                } else {
                    Err(SqlErr::NotGrouped)
                },
            },
        },
        Expr::Paren(x) => bind(*x, cx, aggs),
        Expr::Not(x) => match bind(*x, cx, aggs) {
            Err(e) => Err(e),
            Ok(b) => if fits(b.ty, Ty::Bool) {
                Ok(Bound { e: RExpr::Not(Box::new(b.e)), ty: Some(Ty::Bool), aggs: b.aggs })
            } else {
                Err(SqlErr::WrongType)
            },
        },
        Expr::Neg(x) => if (*x) matches Expr::Num(n) && n == 0x8000_0000_0000_0000 {
            // the one literal whose value fits only with its sign
            b_lit(Val::Int(i64::MIN), aggs)
        } else {
            match bind(*x, cx, aggs) {
                Err(e) => Err(e),
                Ok(b) => if fits(b.ty, Ty::Int) {
                    Ok(Bound { e: RExpr::Neg(Box::new(b.e)), ty: Some(Ty::Int), aggs: b.aggs })
                } else {
                    Err(SqlErr::WrongType)
                },
            }
        },
        Expr::IsNull(x, not) => match bind(*x, cx, aggs) {
            Err(e) => Err(e),
            Ok(b) => {
                let i = RExpr::IsNull(Box::new(b.e));
                Ok(Bound { e: if not { RExpr::Not(Box::new(i)) } else { i }, ty: Some(Ty::Bool), aggs: b.aggs })
            },
        },
        Expr::Bin(o, l, r) => match bind(*l, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => match bind(*r, cx, a.aggs) {
                Err(e) => Err(e),
                Ok(b) => b_bin(o, a, b),
            },
        },
        Expr::NotLike(l, r) => match bind(*l, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => match bind(*r, cx, a.aggs) {
                Err(e) => Err(e),
                Ok(b) => match b_bin(BinOp::Like, a, b) {
                    Err(e) => Err(e),
                    Ok(x) => Ok(Bound { e: b_not(true, x.e), ..x }),
                },
            },
        },
        // x IN (a, b) is x = a OR x = b
        Expr::In(x, not, l) => if repeats(*x) {
            Err(SqlErr::TooMany)
        } else {
            match bind(*x, cx, aggs) {
                Err(e) => Err(e),
                Ok(a) => match match *l {
                    Expr::Sub(Use::List, k) => b_among(a, k, cx.args),
                    _ => bind_in(a.e, a.ty, *l, cx, a.aggs),
                } {
                    Err(e) => Err(e),
                    Ok(b) => Ok(Bound { e: b_not(not, b.e), ..b }),
                },
            }
        },
        // x BETWEEN a AND b is x >= a AND x <= b
        Expr::Between(x, not, l, r) => if repeats(*x) {
            Err(SqlErr::TooMany)
        } else {
            match bind(*x, cx, aggs) {
                Err(e) => Err(e),
                Ok(x) => match bind(*l, cx, x.aggs) {
                    Err(e) => Err(e),
                    Ok(a) => match bind(*r, cx, a.aggs) {
                        Err(e) => Err(e),
                        Ok(b) => match (b_bin(BinOp::Ge, x, a), b_bin(BinOp::Le, x, b)) {
                            (Err(e), _) => Err(e),
                            (_, Err(e)) => Err(e),
                            (Ok(p), Ok(q)) => Ok(
                                Bound {
                                    e: b_not(not, RExpr::Bin(BinOp::And, Box::new(p.e), Box::new(q.e))),
                                    ty: Some(Ty::Bool),
                                    aggs: b.aggs,
                                },
                            ),
                        },
                    },
                },
            }
        },
        // the parts are bound from the last to the first; without ELSE it is ELSE NULL
        Expr::Case(of, b) => {
            let els = match *b {
                Expr::Bin(BinOp::Else, _, e) => bind(*e, cx, aggs),
                _ => b_lit(Val::Null, aggs),
            };
            let arms = match *b {
                Expr::Bin(BinOp::Else, l, _) => *l,
                _ => *b,
            };
            match els {
                Err(e) => Err(e),
                Ok(els) => if of {
                    let x = case_of(arms);
                    if repeats(x) {
                        Err(SqlErr::TooMany)
                    } else {
                        match bind(x, cx, els.aggs) {
                            Err(e) => Err(e),
                            Ok(x) => bind_case(arms, Some((x.e, x.ty)), cx, Bound { aggs: x.aggs, ..els }),
                        }
                    }
                } else {
                    bind_case(arms, None, cx, els)
                },
            }
        },
        Expr::Call(f, x) => bind_call(f, *x, cx, aggs),
        Expr::CountStar => b_agg(cx, AggFn::Count, RExpr::Lit(Val::Bool(true)), Some(Ty::Int), aggs),
        Expr::Agg(f, x) => match bind(*x, Cx { group: None, ..cx }, Seq::empty()) {
            Err(e) => Err(e),
            Ok(b) => if names_col(*x) && cols_below(b.e, 0) {
                // all its columns are of a query around: by the standard it is an aggregate of that
                Err(SqlErr::NotGrouped)
            } else {
                match agg_ty(f, b.ty) {
                    Err(e) => Err(e),
                    Ok(t) => b_agg(cx, f, b.e, t, aggs),
                }
            },
        },
    }
}

/// `x = a OR x = b ..` for the list `l`.
pub open spec fn bind_in(x: SRExpr, ty: OTy, l: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases l, 1int,
{
    match l {
        Expr::Bin(BinOp::Comma, s, last) => match bind_in(x, ty, *s, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => match bind(*last, cx, a.aggs) {
                Err(e) => Err(e),
                Ok(b) => match b_bin(BinOp::Eq, Bound { e: x, ty, aggs }, b) {
                    Err(e) => Err(e),
                    Ok(b) => b_bin(BinOp::Or, a, b),
                },
            },
        },
        _ => match bind(l, cx, aggs) {
            Err(e) => Err(e),
            Ok(b) => b_bin(BinOp::Eq, Bound { e: x, ty, aggs }, b),
        },
    }
}

pub open spec fn bind_call(f: Name, x: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases x, 2int,
{
    if f == b"coalesce"@ {
        bind_coalesce(x, cx, aggs)
    } else if f == b"cast"@ {
        bind_cast(x, cx, aggs)
    } else if fun3_of(f) is Some {
        bind_args(fun3_of(f)->0, x, cx, aggs)
    } else {
        match fun_of(f) {
            None => Err(SqlErr::Syntax),
            Some(f) => match bind(x, cx, aggs) {
                Err(e) => Err(e),
                Ok(b) => b_fun(f, b),
            },
        }
    }
}

/// `CAST(x AS type)`: `x` is the whole between the parentheses.
pub open spec fn bind_cast(x: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases x, 1int,
{
    match x {
        Expr::Bin(BinOp::As, x, t) => match *t {
            Expr::Type(t) => match bind(*x, cx, aggs) {
                Err(e) => Err(e),
                Ok(b) => Ok(b_cast(b, t)),
            },
            _ => Err(SqlErr::Syntax),
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// A call of a function of two or three arguments.
pub open spec fn bind_args(f: Fun3, x: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases x, 1int,
{
    match x {
        Expr::Bin(BinOp::Comma, l, last) => match *l {
            Expr::Bin(BinOp::Comma, a, b) => if f is NullIf {
                Err(SqlErr::Syntax)
            } else {
                match bind(*a, cx, aggs) {
                    Err(e) => Err(e),
                    Ok(a) => match bind(*b, cx, a.aggs) {
                        Err(e) => Err(e),
                        Ok(b) => match bind(*last, cx, b.aggs) {
                            Err(e) => Err(e),
                            Ok(c) => b_fun3(f, a, b, c),
                        },
                    },
                }
            },
            _ => match may_lack(f) {
                None => Err(SqlErr::Syntax),
                Some(c) => match bind(*l, cx, aggs) {
                    Err(e) => Err(e),
                    Ok(a) => match bind(*last, cx, a.aggs) {
                        Err(e) => Err(e),
                        Ok(b) => b_fun3(f, a, b, Bound { e: RExpr::Lit(c), ty: ty_of(c), aggs: b.aggs }),
                    },
                },
            },
        },
        _ => Err(SqlErr::Syntax),
    }
}

pub open spec fn bind_coalesce(l: SExpr, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound>
    decreases l, 1int,
{
    match l {
        Expr::Bin(BinOp::Comma, s, last) => match bind_coalesce(*s, cx, aggs) {
            Err(e) => Err(e),
            Ok(a) => match bind(*last, cx, a.aggs) {
                Err(e) => Err(e),
                Ok(b) => b_coalesce(a, b),
            },
        },
        _ => bind(l, cx, aggs),
    }
}

/// The arms `c THEN v WHEN ..`, `els` if none of them is taken. `x` is what `CASE x` compares, and the arms begin after it.
pub open spec fn bind_case(arms: SExpr, x: Option<(SRExpr, OTy)>, cx: Cx, els: Bound) -> Res<Bound>
    decreases arms, 1int,
{
    let (before, arm) = match arms {
        Expr::Bin(BinOp::When, l, r) => (Some(l), *r),
        _ => (None, arms),
    };
    match arm {
        Expr::Bin(BinOp::Then, c, v) => match bind(*v, cx, els.aggs) {
            Err(e) => Err(e),
            Ok(v) => match bind(*c, cx, v.aggs) {
                Err(e) => Err(e),
                Ok(c) => match b_when(x, c) {
                    Err(e) => Err(e),
                    Ok(c) => match b_if(c.e, Bound { aggs: c.aggs, ..v }, els) {
                        Err(e) => Err(e),
                        Ok(r) => match before {
                            Some(l) => if x is Some && !(*l matches Expr::Bin(BinOp::When, _, _)) {
                                Ok(r)
                            } else {
                                bind_case(*l, x, cx, r)
                            },
                            None => if x is Some { Err(SqlErr::Syntax) } else { Ok(r) },
                        },
                    },
                },
            },
        },
        _ => Err(SqlErr::Syntax),
    }
}

/// Binds an expression that must have type `want`.
pub open spec fn bind_as(e: SExpr, cx: Cx, aggs: Seq<SAgg>, want: Ty) -> Res<Bound> {
    match bind(e, cx, aggs) {
        Err(e) => Err(e),
        Ok(b) => if fits(b.ty, want) {
            Ok(b)
        } else {
            Err(SqlErr::WrongType)
        },
    }
}

pub open spec fn always() -> SRExpr {
    RExpr::Lit(Val::Bool(true))
}

/// A condition, or its absence.
pub open spec fn bind_cond(w: Option<SExpr>, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound> {
    match w {
        None => Ok(Bound { e: always(), ty: Some(Ty::Bool), aggs }),
        Some(e) => bind_as(e, cx, aggs, Ty::Bool),
    }
}

/// Whether a column is named in it.
pub open spec fn names_col(e: SExpr) -> bool
    decreases e,
{
    match e {
        Expr::Col(_, _) => true,
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Case(_, x) | Expr::Call(_, x) | Expr::Agg(_, x) => names_col(*x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) | Expr::In(l, _, r) => names_col(*l) || names_col(*r),
        Expr::Between(x, _, a, b) => names_col(*x) || names_col(*a) || names_col(*b),
        _ => false,
    }
}

pub open spec fn has_agg(e: SExpr) -> bool
    decreases e,
{
    match e {
        Expr::CountStar | Expr::Agg(_, _) => true,
        Expr::Paren(x) | Expr::Not(x) | Expr::Neg(x) | Expr::IsNull(x, _) | Expr::Case(_, x) | Expr::Call(_, x) => has_agg(*x),
        Expr::Bin(_, l, r) | Expr::NotLike(l, r) | Expr::In(l, _, r) => has_agg(*l) || has_agg(*r),
        Expr::Between(x, _, a, b) => has_agg(*x) || has_agg(*a) || has_agg(*b),
        _ => false,
    }
}

// ==== SELECT ====

pub open spec fn known_as(t: STableRef) -> Name {
    match t.alias {
        Some(a) => a,
        None => t.table,
    }
}

pub open spec fn scope_of(t: Name, cols: Seq<SCol>) -> Scope {
    cols.map_values(|c: SCol| SScopeCol { table: t, col: c })
}

/// A table that is joined to the rows of those before it.
pub ghost struct SStep {
    pub table: Name,
    /// The number of its columns, and with those of the tables before it.
    pub width: usize,
    pub to: usize,
    pub on: SRExpr,
    /// LEFT JOIN: a row without a partner stays, with NULLs for the columns of this table.
    pub left: bool,
    /// RIGHT JOIN: a row of this table without a partner stays, with NULLs for the columns before. FULL JOIN is both.
    pub right: bool,
}

/// FROM: the tables before the first LEFT, RIGHT or FULL JOIN, their `base` columns and ON conditions; the tables from there on, one step for
/// each; and all the names and columns in scope.
pub ghost struct SFrom {
    pub tables: Seq<Name>,
    pub base: usize,
    pub on: SRExpr,
    pub steps: Seq<SStep>,
    pub known: Seq<Name>,
    pub scope: Scope,
}

pub open spec fn from0() -> SFrom {
    SFrom { tables: Seq::empty(), base: 0, on: always(), steps: Seq::empty(), known: Seq::empty(), scope: Seq::empty() }
}

/// Adds a table; its ON sees it and the tables before it.
pub open spec fn add_table(f: SFrom, t: STableRef, on: Option<SExpr>, kind: JoinKind, args: SArgs, db: SDb) -> Res<SFrom> {
    let n = known_as(t);
    if !db.dom().contains(t.table) {
        Err(SqlErr::NoSuchTable)
    } else if f.known.contains(n) {
        Err(SqlErr::DuplicateTable)
    } else if f.known.len() >= MAX_JOIN {
        Err(SqlErr::TooMany)
    } else {
        let scope = f.scope + scope_of(n, db[t.table].schema.cols);
        match bind_cond(on, Cx { scope, args, group: None, cols: Seq::empty() }, Seq::empty()) {
            Err(e) => Err(e),
            Ok(b) => {
                let g = SFrom { known: f.known.push(n), scope, ..f };
                Ok(
                    if is_left(kind) || is_right(kind) || f.steps.len() > 0 {
                        let s = SStep {
                            table: t.table,
                            width: db[t.table].schema.cols.len() as usize,
                            to: scope.len() as usize,
                            on: b.e,
                            left: is_left(kind),
                            right: is_right(kind),
                        };
                        SFrom { steps: f.steps.push(s), ..g }
                    } else {
                        SFrom {
                            tables: f.tables.push(t.table),
                            base: scope.len() as usize,
                            on: if on is None { f.on } else { RExpr::Bin(BinOp::And, Box::new(f.on), Box::new(b.e)) },
                            ..g
                        }
                    },
                )
            },
        }
    }
}

pub open spec fn is_left(j: JoinKind) -> bool {
    j is Left || j is LeftOuter || j is Full || j is FullOuter
}

pub open spec fn is_right(j: JoinKind) -> bool {
    j is Right || j is RightOuter || j is Full || j is FullOuter
}

pub open spec fn add_joins(f: SFrom, js: Seq<SJoinItem>, args: SArgs, db: SDb) -> Res<SFrom>
    decreases js.len(),
{
    if js.len() == 0 {
        Ok(f)
    } else {
        match add_table(f, js[0].t, js[0].on, js[0].kind, args, db) {
            Err(e) => Err(e),
            Ok(g) => add_joins(g, js.skip(1), args, db),
        }
    }
}

pub open spec fn bind_from(q: SSelect, args: SArgs, db: SDb) -> Res<SFrom> {
    match q.from {
        None => Ok(from0()),
        Some(t) => match add_table(from0(), t, None, JoinKind::Comma, args, db) {
            Err(e) => Err(e),
            Ok(f) => add_joins(f, q.joins, args, db),
        },
    }
}

pub open spec fn bind_group(g: Seq<SColRef>, sc: Scope) -> Res<Seq<usize>>
    decreases g.len(),
{
    if g.len() == 0 {
        Ok(Seq::empty())
    } else {
        match bind_group(g.drop_last(), sc) {
            Err(e) => Err(e),
            Ok(s) => match resolve(sc, g.last().table, g.last().name) {
                Err(e) => Err(e),
                Ok(i) => Ok(s.push(i as usize)),
            },
        }
    }
}

/// A query is grouped when it has GROUP BY, HAVING or an aggregate.
pub open spec fn is_grouped(q: SSelect) -> bool {
    ||| q.group.len() > 0
    ||| q.having is Some
    ||| exists|i: int| 0 <= i < q.items.len() && has_agg((#[trigger] q.items[i]).e)
    ||| exists|i: int| 0 <= i < q.order.len() && has_agg((#[trigger] q.order[i]).e)
}

/// The type of a column of a UNION, from two of its SELECTs: that of NULL alone fits any.
pub open spec fn both_ty(a: OTy, b: OTy) -> OTy {
    if a is None {
        b
    } else {
        a
    }
}

pub open spec fn same_tys(a: Seq<OTy>, b: Seq<OTy>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is None || b[i] is None || a[i] == b[i]
}

/// The rows of a UNION as a table to ORDER BY: its columns are called as in the first SELECT.
pub open spec fn result_scope(tys: Seq<OTy>, names: Seq<Name>) -> Scope {
    Seq::new(
        tys.len(),
        |i: int|
            SScopeCol {
                table: Seq::empty(),
                col: SCol {
                    name: if i < names.len() {
                        names[i]
                    } else {
                        Seq::empty()
                    },
                    ty: match tys[i] {
                        Some(t) => t,
                        // only NULLs
                        None => Ty::Int,
                    },
                    not_null: false,
                    default: Val::Null,
                },
            },
    )
}

/// ORDER BY and LIMIT of a UNION, as a query over its rows.
pub open spec fn bind_ending(order: Seq<SOrderItem>, limit: Option<SLimitC>, tys: Seq<OTy>, names: Seq<Name>, args: SArgs) -> Res<SQuery> {
    let sc = result_scope(tys, names);
    let cx = Cx { scope: sc, args, group: None, cols: Seq::empty() };
    match bind_order(order, Seq::empty(), cx, SOutList { es: Seq::empty(), tys: Seq::empty(), names: Seq::empty(), aggs: Seq::empty() }) {
        Err(e) => Err(e),
        Ok(l) => match bind_limit(limit, args) {
            Err(e) => Err(e),
            Ok(win) => Ok(
                SQuery {
                    tables: Seq::empty(),
                    base: 0,
                    on: always(),
                    steps: Seq::empty(),
                    pred: always(),
                    group: None,
                    having: always(),
                    out: star_items(sc, l).es,
                    desc: desc_of(order),
                    tys,
                    names,
                    distinct: false,
                    win,
                },
            ),
        },
    }
}

/// Two parts of a UNION: without ALL no two rows of the result are equal, and it comes sorted. `w` is the number of its columns.
pub open spec fn union_with(a: Seq<SRow>, b: Seq<SRow>, all: bool, w: nat) -> Acc {
    if all || w == 0 {
        Ok(a + b)
    } else {
        group_rows(a + b, w as int, Seq::empty())
    }
}

/// The expressions computed for a result row: first the ORDER BY keys, then the select list.
pub ghost struct SOutList {
    pub es: Seq<SRExpr>,
    /// The types of the select list.
    pub tys: Seq<OTy>,
    pub names: Seq<Name>,
    pub aggs: Seq<SAgg>,
}

/// The item that goes by `n`, from the `i`-th on.
pub open spec fn find_alias(items: Seq<SItem>, n: Name, i: int) -> Option<int>
    decreases items.len() - i,
{
    if i < 0 || i >= items.len() {
        None
    } else if items[i].alias == Some(n) {
        Some(i)
    } else {
        find_alias(items, n, i + 1)
    }
}

/// In ORDER BY, a name on its own means first the select item that goes by it.
pub open spec fn order_expr(e: SExpr, items: Seq<SItem>) -> SExpr {
    match e {
        Expr::Col(None, n) => match find_alias(items, n, 0) {
            Some(i) => items[i].e,
            None => e,
        },
        _ => e,
    }
}

/// An ORDER BY key. A number alone is that column of the result, counted from 1.
pub open spec fn order_key(e: SExpr, items: Seq<SItem>, cx: Cx, aggs: Seq<SAgg>) -> Res<Bound> {
    match e {
        Expr::Num(n) => if 1 <= n <= items.len() {
            bind(items[n - 1].e, cx, aggs)
        } else if items.len() == 0 && 1 <= n <= cx.scope.len() && cx.group is None {
            Ok(Bound { e: RExpr::Col((n - 1) as usize), ty: Some(cx.scope[n - 1].col.ty), aggs })
        } else {
            Err(SqlErr::NoSuchColumn)
        },
        _ => bind(order_expr(e, items), cx, aggs),
    }
}

pub open spec fn bind_order(o: Seq<SOrderItem>, items: Seq<SItem>, cx: Cx, l: SOutList) -> Res<SOutList>
    decreases o.len(),
{
    if o.len() == 0 {
        Ok(l)
    } else {
        match order_key(o[0].e, items, cx, l.aggs) {
            Err(e) => Err(e),
            Ok(b) => bind_order(o.skip(1), items, cx, SOutList { es: l.es.push(b.e), aggs: b.aggs, ..l }),
        }
    }
}

/// The name of a result column: its alias, or the column's own name, or `?column?`.
pub open spec fn item_name(i: SItem) -> Name {
    match i.alias {
        Some(a) => a,
        None => match i.e {
            Expr::Col(_, c) => c,
            _ => b"?column?"@,
        },
    }
}

pub open spec fn bind_items(items: Seq<SItem>, cx: Cx, l: SOutList) -> Res<SOutList>
    decreases items.len(),
{
    if items.len() == 0 {
        Ok(l)
    } else {
        match bind(items[0].e, cx, l.aggs) {
            Err(e) => Err(e),
            Ok(b) => bind_items(
                items.skip(1),
                cx,
                SOutList { es: l.es.push(b.e), tys: l.tys.push(b.ty), names: l.names.push(item_name(items[0])), aggs: b.aggs },
            ),
        }
    }
}

/// `SELECT *`: every column in scope.
pub open spec fn star_items(sc: Scope, l: SOutList) -> SOutList {
    SOutList {
        es: l.es + Seq::new(sc.len(), |i: int| RExpr::Col(i as usize)),
        tys: l.tys + sc.map_values(|c: SScopeCol| Some(c.col.ty)),
        names: l.names + sc.map_values(|c: SScopeCol| c.col.name),
        aggs: l.aggs,
    }
}

/// A LIMIT or OFFSET: a number, or a parameter that is one.
pub open spec fn limit_val(e: SExpr, args: SArgs) -> Res<nat> {
    match e {
        Expr::Num(n) => Ok(n as nat),
        Expr::Param(n) => if 1 <= n <= args.params.len() {
            match args.params[n - 1] {
                Val::Int(i) => if i >= 0 {
                    Ok(i as nat)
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

/// How many result rows to leave out, and how many to give after those.
pub ghost struct SWindow {
    pub skip: nat,
    pub take: Option<nat>,
}

pub open spec fn bind_limit(l: Option<SLimitC>, args: SArgs) -> Res<SWindow> {
    match l {
        None => Ok(SWindow { skip: 0, take: None }),
        Some(l) => match limit_val(l.n, args) {
            Err(e) => Err(e),
            Ok(n) => match l.off {
                None => Ok(SWindow { skip: 0, take: Some(n) }),
                Some(o) => match limit_val(o, args) {
                    Err(e) => Err(e),
                    Ok(m) => Ok(SWindow { skip: m, take: Some(n) }),
                },
            },
        },
    }
}

/// The conjuncts of `e` that need only the first `n` columns.
pub open spec fn early(e: SRExpr, n: usize) -> SRExpr
    decreases e,
{
    match e {
        RExpr::Bin(BinOp::And, l, r) => RExpr::Bin(BinOp::And, Box::new(early(*l, n)), Box::new(early(*r, n))),
        _ => if cols_below(e, n as int) {
            e
        } else {
            always()
        },
    }
}

/// Every column of `e` is below `n`.
pub open spec fn cols_below(e: SRExpr, n: int) -> bool
    decreases e,
{
    match e {
        RExpr::Lit(_) => true,
        RExpr::Col(i) => i < n,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => cols_below(*x, n),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => cols_below(*l, n) && cols_below(*r, n),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => cols_below(*c, n) && cols_below(*l, n) && cols_below(*r, n),
    }
}

/// A row that WHERE takes out in the end need not be joined first: an inner join also tests the conjuncts of WHERE that it can. A
/// LEFT or RIGHT JOIN does not, because there a condition decides who is a partner, not which rows stay.
pub open spec fn step_with(s: SStep, w: SRExpr) -> SStep {
    if s.left || s.right {
        s
    } else {
        SStep { on: RExpr::Bin(BinOp::And, Box::new(s.on), Box::new(early(w, s.to))), ..s }
    }
}

/// What may be tested early of the condition `w` of WHERE: nothing if there is a RIGHT JOIN, where a row that went early would leave
/// its partner without one, and so add a row.
pub open spec fn early_where(steps: Seq<SStep>, w: SRExpr) -> SRExpr {
    if exists|i: int| 0 <= i < steps.len() && (#[trigger] steps[i]).right {
        always()
    } else {
        w
    }
}

/// A bound SELECT.
pub ghost struct SQuery {
    /// The tables whose cross product is the source, or, if there are `steps`, what these start with.
    pub tables: Seq<Name>,
    /// The number of their columns, and the condition they must meet before the steps.
    pub base: usize,
    pub on: SRExpr,
    pub steps: Seq<SStep>,
    /// What a source row must meet: WHERE, and if there are no steps ON as well.
    pub pred: SRExpr,
    /// GROUP BY columns and aggregates; `None` when the query is not grouped.
    pub group: Option<(Seq<usize>, Seq<SAgg>)>,
    /// HAVING, over the group's row.
    pub having: SRExpr,
    /// ORDER BY keys then select list, over a source row or a group's row.
    pub out: Seq<SRExpr>,
    pub desc: Seq<bool>,
    /// The types and names of the select list.
    pub tys: Seq<OTy>,
    pub names: Seq<Name>,
    /// No two equal rows.
    pub distinct: bool,
    pub win: SWindow,
}

/// With DISTINCT, only what is selected can order the result: the first `k` of `es` are the ORDER BY keys, the others the
/// select list. So rows that agree in the list agree in the keys.
pub open spec fn order_listed(es: Seq<SRExpr>, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> #[trigger] es.skip(k).contains(es[i])
}

pub open spec fn desc_of(o: Seq<SOrderItem>) -> Seq<bool> {
    o.map_values(|x: SOrderItem| x.dir == Some(true))
}

/// `cols`: the hidden columns, which stand after those of FROM. ON and LIMIT cannot use them.
pub open spec fn bind_select(q: SSelect, args: SArgs, cols: Seq<Hidden>, db: SDb) -> Res<SQuery> {
    match bind_from(q, args, db) {
        Err(e) => Err(e),
        Ok(f) => match bind_cond(q.wher, Cx { scope: f.scope, args, group: None, cols }, Seq::empty()) {
            Err(e) => Err(e),
            Ok(w) => match bind_group(q.group, f.scope) {
                Err(e) => Err(e),
                Ok(g) => {
                    let grouped = is_grouped(q);
                    let cx = Cx { scope: f.scope, args, group: if grouped { Some(g) } else { None }, cols };
                    match bind_cond(q.having, cx, Seq::empty()) {
                        Err(e) => Err(e),
                        Ok(h) => match bind_order(q.order, q.items, cx, SOutList { es: Seq::empty(), tys: Seq::empty(), names: Seq::empty(), aggs: h.aggs }) {
                            Err(e) => Err(e),
                            Ok(l) => match if q.items.len() == 0 {
                                if q.from is None {
                                    Err(SqlErr::NoSuchTable)
                                } else if grouped {
                                    Err(SqlErr::NotGrouped)
                                } else {
                                    Ok(star_items(f.scope, l))
                                }
                            } else {
                                bind_items(q.items, cx, l)
                            } {
                                Err(e) => Err(e),
                                Ok(l) => match bind_limit(q.limit, args) {
                                    Err(e) => Err(e),
                                    Ok(win) => if q.distinct && !order_listed(l.es, q.order.len() as int) {
                                        Err(SqlErr::NotGrouped)
                                    } else { Ok(
                                        SQuery {
                                            tables: f.tables,
                                            base: f.base,
                                            on: RExpr::Bin(BinOp::And, Box::new(f.on), Box::new(early(early_where(f.steps, w.e), f.base))),
                                            steps: f.steps.map_values(|s: SStep| step_with(s, early_where(f.steps, w.e))),
                                            pred: if f.steps.len() == 0 {
                                                RExpr::Bin(BinOp::And, Box::new(f.on), Box::new(w.e))
                                            } else {
                                                w.e
                                            },
                                            group: if grouped { Some((g, l.aggs)) } else { None },
                                            having: h.e,
                                            out: l.es,
                                            desc: desc_of(q.order),
                                            tys: l.tys,
                                            names: l.names,
                                            distinct: q.distinct,
                                            win,
                                        },
                                    ) },
                                },
                            },
                        },
                    }
                },
            },
        },
    }
}

/// Without ORDER BY and DISTINCT, LIMIT ends the query as soon as it has its rows.
pub open spec fn cap_of(q: SQuery) -> Option<nat> {
    match q.win.take {
        Some(n) => if q.desc.len() == 0 && !q.distinct {
            Some(q.win.skip + n)
        } else {
            None
        },
        None => None,
    }
}

pub open spec fn cut(rs: Seq<SRow>, w: SWindow) -> Seq<SRow> {
    let s = if w.skip >= rs.len() {
        Seq::empty()
    } else {
        rs.skip(w.skip as int)
    };
    match w.take {
        Some(n) => if n < s.len() {
            s.take(n as int)
        } else {
            s
        },
        None => s,
    }
}

/// Sorted by the keys, cut to LIMIT and OFFSET, the keys dropped.
pub open spec fn finish(rs: Seq<SRow>, q: SQuery) -> Seq<SRow> {
    cut(sort(rs, q.desc), q.win).map_values(|r: SRow| r.skip(q.desc.len() as int))
}

/// What a grouped query first computes on every source row: the group columns, then the arguments of the aggregates.
pub open spec fn agg_stage(pred: SRExpr, g: Seq<usize>, aggs: Seq<SAgg>) -> SStage {
    SStage { pred, out: g.map_values(|i: usize| RExpr::Col(i)) + aggs.map_values(|a: SAgg| a.arg), cap: None }
}

/// With DISTINCT the rows are grouped by all they have, so they come in their own order unless ORDER BY gives another.
pub open spec fn unrepeated(rs: Seq<SRow>, q: SQuery) -> Res<Seq<SRow>> {
    if q.distinct && q.out.len() > 0 {
        group_rows(rs, q.out.len() as int, Seq::empty())
    } else {
        Ok(rs)
    }
}

/// What the first pass computes on each source row that ON and WHERE leave.
pub open spec fn first_stage(q: SQuery) -> SStage {
    match q.group {
        None => SStage { pred: q.pred, out: q.out, cap: cap_of(q) },
        Some((g, aggs)) => agg_stage(q.pred, g, aggs),
    }
}

/// Of a grouped query, `rs` being what the first pass gave: the groups that HAVING leaves.
pub open spec fn grouped(rs: Seq<SRow>, q: SQuery) -> Acc {
    match q.group {
        None => Ok(rs),
        Some((g, aggs)) => match group_rows(rs, g.len() as int, aggs.map_values(|a: SAgg| a.f)) {
            Err(e) => Err(e),
            Ok(gs) => collect(SStage { pred: q.having, out: q.out, cap: cap_of(q) }, gs),
        },
    }
}

/// From what the first pass gave to the result.
pub open spec fn end_query(rs: Seq<SRow>, q: SQuery) -> Res<Seq<SRow>> {
    match grouped(rs, q) {
        Err(e) => Err(e),
        Ok(rs) => match unrepeated(rs, q) {
            Err(e) => Err(e),
            Ok(rs) => Ok(finish(rs, q)),
        },
    }
}

/// The first `n` columns as they are.
pub open spec fn own_cols(n: nat) -> Seq<SRExpr> {
    Seq::new(n, |i: int| RExpr::Col(i as usize))
}

pub open spec fn nulls(n: nat) -> SRow {
    Seq::new(n, |i: int| Val::Null)
}

pub open spec fn step_stage(s: SStep) -> SStage {
    SStage { pred: s.on, out: own_cols(s.to as nat), cap: None }
}

/// The row `w` with each of its partners in the table of the step; in a LEFT JOIN with NULLs if it has none.
pub open spec fn mates(w: SRow, s: SStep, db: SDb) -> Acc {
    match collect(step_stage(s), cross(w, seq![db[s.table].rows])) {
        Err(e) => Err(e),
        Ok(m) => if s.left && m.len() == 0 {
            Ok(seq![w + nulls(s.width as nat)])
        } else {
            Ok(m)
        },
    }
}

pub open spec fn join_rows(ws: Seq<SRow>, s: SStep, db: SDb) -> Acc
    decreases ws.len(),
{
    if ws.len() == 0 {
        Ok(Seq::empty())
    } else {
        match join_rows(ws.drop_last(), s, db) {
            Err(e) => Err(e),
            Ok(a) => match mates(ws.last(), s, db) {
                Err(e) => Err(e),
                Ok(m) => Ok(a + m),
            },
        }
    }
}

/// The number of columns of the tables before the step.
pub open spec fn cols_before(s: SStep) -> nat {
    if s.to >= s.width {
        (s.to - s.width) as nat
    } else {
        0
    }
}

/// The joined row `x` has the table's row `r` behind the first `k` columns.
pub open spec fn has_behind(x: SRow, k: nat, r: SRow) -> bool {
    x.len() == k + r.len() && x.skip(k as int) == r
}

/// The rows of `rs` that are in none of the joined rows `a`, with NULLs for the `k` columns before. (No two rows of a table are
/// equal, and none is all NULL, so this is: that have no partner.)
pub open spec fn alone(a: Seq<SRow>, k: nat, rs: Seq<SRow>) -> Seq<SRow>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        let l = alone(a, k, rs.drop_last());
        if exists|i: int| 0 <= i < a.len() && has_behind(#[trigger] a[i], k, rs.last()) {
            l
        } else {
            l.push(nulls(k) + rs.last())
        }
    }
}

/// The rows after a step: those before it with their partners, then in a RIGHT JOIN the table's rows that are nobody's partner.
pub open spec fn join_step(ws: Seq<SRow>, s: SStep, db: SDb) -> Acc {
    match join_rows(ws, s, db) {
        Err(e) => Err(e),
        Ok(a) => if s.right {
            Ok(a + alone(a, cols_before(s), db[s.table].rows))
        } else {
            Ok(a)
        },
    }
}

pub open spec fn join_steps(ws: Seq<SRow>, steps: Seq<SStep>, db: SDb) -> Acc
    decreases steps.len(),
{
    if steps.len() == 0 {
        Ok(ws)
    } else {
        match join_step(ws, steps[0], db) {
            Err(e) => Err(e),
            Ok(r) => join_steps(r, steps.skip(1), db),
        }
    }
}

pub open spec fn base_stage(q: SQuery) -> SStage {
    SStage { pred: q.on, out: own_cols(q.base as nat), cap: None }
}

pub open spec fn product(q: SQuery, db: SDb) -> Seq<SRow> {
    cross(Seq::empty(), q.tables.map_values(|n: Name| db[n].rows))
}

/// The rows that FROM gives. Without a LEFT, RIGHT or FULL JOIN it is the cross product, and ON is a part of WHERE.
pub open spec fn source(q: SQuery, db: SDb) -> Acc {
    if q.steps.len() == 0 {
        Ok(product(q, db))
    } else {
        match collect(base_stage(q), product(q, db)) {
            Err(e) => Err(e),
            Ok(ws) => join_steps(ws, q.steps, db),
        }
    }
}

pub open spec fn first_rows(q: SQuery, db: SDb) -> Acc {
    match source(q, db) {
        Err(e) => Err(e),
        Ok(src) => collect(first_stage(q), src),
    }
}

pub open spec fn run_query(q: SQuery, db: SDb) -> Acc {
    match first_rows(q, db) {
        Err(e) => Err(e),
        Ok(rs) => end_query(rs, q),
    }
}

// ==== changing tables ====

/// `r` into the rows in primary-key order.
pub open spec fn insert_key(sc: SSchema, rows: Seq<SRow>, r: SRow) -> Seq<SRow>
    decreases rows.len(),
{
    if rows.len() == 0 {
        seq![r]
    } else if row_lt(key_of(sc, rows.last()), key_of(sc, r)) {
        rows.push(r)
    } else {
        insert_key(sc, rows.drop_last(), r).push(rows.last())
    }
}

pub open spec fn has_key(sc: SSchema, rows: Seq<SRow>, k: SRow) -> bool {
    exists|i: int| 0 <= i < rows.len() && key_of(sc, #[trigger] rows[i]) == k
}

pub open spec fn clashes(x: SIndex, rows: Seq<SRow>, r: SRow) -> bool {
    exists|i: int| 0 <= i < rows.len() && #[trigger] clash(x, rows[i], r)
}

/// The primary key or a UNIQUE index forbids `r` beside `rows`.
pub open spec fn taken(sc: SSchema, rows: Seq<SRow>, r: SRow) -> bool {
    has_key(sc, rows, key_of(sc, r)) || exists|k: int| 0 <= k < sc.idx.len() && clashes(#[trigger] sc.idx[k], rows, r)
}

/// Inserts `new` one by one; the first row that the schema or a row already there forbids decides the error.
pub open spec fn insert_all(sc: SSchema, rows: Seq<SRow>, new: Seq<SRow>) -> Res<Seq<SRow>>
    decreases new.len(),
{
    if new.len() == 0 {
        Ok(rows)
    } else {
        match check_new(sc, new[0]) {
            Err(e) => Err(e),
            Ok(_) => if taken(sc, rows, new[0]) {
                Err(SqlErr::Unique)
            } else {
                insert_all(sc, insert_key(sc, rows, new[0]), new.skip(1))
            },
        }
    }
}

/// Column numbers of the names `ns` of table `n`; a name twice is an error.
pub open spec fn bind_cols(sc: Scope, ns: Seq<Name>) -> Res<Seq<usize>>
    decreases ns.len(),
{
    if ns.len() == 0 {
        Ok(Seq::empty())
    } else {
        match bind_cols(sc, ns.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match resolve(sc, None, ns.last()) {
                Err(e) => Err(e),
                Ok(i) => if pos_of(s, i as usize) < s.len() {
                    Err(SqlErr::DuplicateColumn)
                } else {
                    Ok(s.push(i as usize))
                },
            },
        }
    }
}

/// Binds `es[i]` for column `cols[i]`.
pub open spec fn bind_vals(es: Seq<SExpr>, cols: Seq<usize>, tc: Seq<SCol>, cx: Cx) -> Res<Seq<SRExpr>>
    decreases es.len(),
{
    if es.len() == 0 {
        Ok(Seq::empty())
    } else {
        match bind_vals(es.drop_last(), cols, tc, cx) {
            Err(e) => Err(e),
            Ok(s) => match bind_as(es.last(), cx, Seq::empty(), tc[cols[es.len() - 1] as int].ty) {
                Err(e) => Err(e),
                Ok(b) => Ok(s.push(b.e)),
            },
        }
    }
}

/// Binds the VALUES rows.
pub open spec fn bind_rows(rs: Seq<Seq<SExpr>>, cols: Seq<usize>, tc: Seq<SCol>, cx: Cx) -> Res<Seq<Seq<SRExpr>>>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match bind_rows(rs.drop_last(), cols, tc, cx) {
            Err(e) => Err(e),
            Ok(s) => if rs.last().len() != cols.len() {
                Err(SqlErr::WrongCount)
            } else {
                match bind_vals(rs.last(), cols, tc, cx) {
                    Err(e) => Err(e),
                    Ok(r) => Ok(s.push(r)),
                }
            },
        }
    }
}

/// The expressions of a whole row of `n` columns: `es[i]` for column `cols[i]`, and `rest` of it for the others.
pub open spec fn place(cols: Seq<usize>, es: Seq<SRExpr>, n: nat, rest: spec_fn(int) -> SRExpr) -> Seq<SRExpr> {
    Seq::new(n, |j: int| if pos_of(cols, j as usize) < cols.len() { es[pos_of(cols, j as usize)] } else { rest(j) })
}

/// The new rows, all computed before any is inserted.
pub open spec fn eval_rows(rs: Seq<Seq<SRExpr>>) -> Res<Seq<SRow>>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match eval_rows(rs.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match eval_all(rs.last(), Seq::empty()) {
                Err(e) => Err(e),
                Ok(r) => Ok(s.push(r)),
            },
        }
    }
}

pub open spec fn all_cols(n: nat) -> Seq<usize> {
    Seq::new(n, |i: int| i as usize)
}

/// The columns that an INSERT gives values for: those named, or all.
pub open spec fn target_cols(sc: SSchema, name: Name, cols: Seq<Name>) -> Res<Seq<usize>> {
    if cols.len() == 0 {
        Ok(all_cols(sc.cols.len()))
    } else {
        bind_cols(scope_of(name, sc.cols), cols)
    }
}

/// The rows to insert.
#[verifier::opaque]
pub open spec fn plan_insert(t: STable, name: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs) -> Res<
    Seq<SRow>,
> {
    let tc = t.schema.cols;
    match target_cols(t.schema, name, cols) {
        Err(e) => Err(e),
        Ok(cs) => match bind_rows(rows, cs, tc, Cx { scope: Seq::empty(), args, group: None, cols: Seq::empty() }) {
            Err(e) => Err(e),
            Ok(rs) => eval_rows(rs.map_values(|es: Seq<SRExpr>| place(cs, es, tc.len(), |j: int| RExpr::Lit(tc[j].default)))),
        },
    }
}

/// The `i`-th value of a row. (The rows of a query have all their values; NULL for more makes this total.)
pub open spec fn cell(r: SRow, i: int) -> SVal {
    if 0 <= i < r.len() {
        r[i]
    } else {
        Val::Null
    }
}

/// A whole row for a table with the columns `tc`: `r[i]` for column `cols[i]`, and the DEFAULT of the others.
pub open spec fn filled(cols: Seq<usize>, r: SRow, tc: Seq<SCol>) -> SRow {
    Seq::new(tc.len(), |j: int| if pos_of(cols, j as usize) < cols.len() { cell(r, pos_of(cols, j as usize) as int) } else { tc[j].default })
}

/// The types `tys` go in the columns `cols` of `tc`.
pub open spec fn fit_all(tys: Seq<OTy>, cols: Seq<usize>, tc: Seq<SCol>) -> bool {
    forall|i: int| 0 <= i < tys.len() ==> fits(#[trigger] tys[i], tc[cols[i] as int].ty)
}

/// INSERT .. SELECT: whether the query fits is known before it runs.
#[verifier::opaque]
pub open spec fn check_source(sc: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Res<Seq<usize>> {
    match target_cols(sc, name, cols) {
        Err(e) => Err(e),
        Ok(cs) => match bind_comp(q, args, db) {
            Err(e) => Err(e),
            Ok(b) => if b.tys.len() != cs.len() {
                Err(SqlErr::WrongCount)
            } else if !fit_all(b.tys, cs, sc.cols) {
                Err(SqlErr::WrongType)
            } else {
                Ok(cs)
            },
        },
    }
}

/// The rows to insert, all of them known before any is inserted.
#[verifier::opaque]
pub open spec fn plan_select(sc: SSchema, name: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Res<Seq<SRow>> {
    match check_source(sc, name, cols, q, args, db) {
        Err(e) => Err(e),
        Ok(cs) => match comp_rows(q, None, args, db) {
            Err(e) => Err(e),
            Ok((_, rs)) => Ok(all_filled(cs, rs, sc.cols)),
        },
    }
}

pub open spec fn all_filled(cs: Seq<usize>, rs: Seq<SRow>, tc: Seq<SCol>) -> Seq<SRow> {
    rs.map_values(|r: SRow| filled(cs, r, tc))
}

pub open spec fn is_hit(pred: SRExpr, r: SRow) -> bool {
    holds(pred, r) == Ok::<bool, SqlErr>(true)
}

/// UPDATE: the changed rows leave the table together, then the new ones are inserted, so that a key may move to one that
/// another changed row had. This is SQL's rule that uniqueness holds at the end of the statement.
pub open spec fn run_update(t: STable, pred: SRExpr, out: Seq<SRExpr>) -> Res<(Seq<SRow>, nat)> {
    match collect(SStage { pred, out, cap: None }, t.rows) {
        Err(e) => Err(e),
        Ok(new) => match insert_all(t.schema, t.rows.filter(|r: SRow| !is_hit(pred, r)), new) {
            Err(e) => Err(e),
            Ok(rows) => Ok((rows, new.len())),
        },
    }
}

/// The condition and the new value of every column.
pub open spec fn bind_update(t: STable, name: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs) -> Res<
    (SRExpr, Seq<SRExpr>),
> {
    bind_change(t, name, sets, wher, args, Seq::empty())
}

/// The same when the values of the subqueries that wait are in the columns `cols` of the row.
pub open spec fn bind_change(t: STable, name: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, cols: Seq<Hidden>) -> Res<
    (SRExpr, Seq<SRExpr>),
> {
    let tc = t.schema.cols;
    let cx = Cx { scope: scope_of(name, tc), args, group: None, cols };
    match bind_cols(cx.scope, sets.map_values(|s: SSetItem| s.name)) {
        Err(e) => Err(e),
        Ok(cs) => match bind_vals(sets.map_values(|s: SSetItem| s.e), cs, tc, cx) {
            Err(e) => Err(e),
            Ok(es) => match bind_cond(wher, cx, Seq::empty()) {
                Err(e) => Err(e),
                Ok(w) => Ok((w.e, place(cs, es, tc.len(), |j: int| RExpr::Col(j as usize)))),
            },
        },
    }
}

pub open spec fn run_delete(t: STable, pred: SRExpr) -> Res<(Seq<SRow>, nat)> {
    match collect(SStage { pred, out: Seq::empty(), cap: None }, t.rows) {
        Err(e) => Err(e),
        Ok(hits) => Ok((t.rows.filter(|r: SRow| !is_hit(pred, r)), hits.len())),
    }
}

// ==== CREATE TABLE ====

/// How many columns carry PRIMARY KEY themselves.
pub open spec fn col_pks(cols: Seq<SColDef>) -> Seq<Name>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Seq::empty()
    } else {
        let s = col_pks(cols.drop_last());
        if has_con(cols.last(), ColCon::PrimaryKey) {
            s.push(cols.last().name)
        } else {
            s
        }
    }
}

pub open spec fn distinct_names(cols: Seq<SColDef>) -> bool {
    forall|i: int, j: int| 0 <= i < j < cols.len() ==> (#[trigger] cols[i]).name != (#[trigger] cols[j]).name
}

/// The constraints of a column, those after its DEFAULT too.
pub open spec fn has_con(c: SColDef, x: ColCon) -> bool {
    c.cons.contains(SColItem::Is(x)) || (c.def matches Some(d) && d.cons.contains(SColItem::Is(x)))
}

/// The value of a literal for a column of type `t`.
pub open spec fn lit_val(l: Lit<Name>, t: Ty) -> Res<SVal> {
    let v: SVal = match l {
        Lit::Null => Val::Null,
        Lit::Bool(b) => Val::Bool(b),
        Lit::Num(n) => Val::Int(n as i64),
        Lit::Neg(n) => Val::Int((-(n as int)) as i64),
        Lit::Str(s) => Val::Text(s),
    };
    if ty_of(v) is Some && ty_of(v) != Some(t) {
        Err(SqlErr::WrongType)
    } else if (l matches Lit::Num(n) && n > i64::MAX) || (l matches Lit::Neg(n) && n > i64::MAX + 1) {
        Err(SqlErr::OutOfRange)
    } else {
        Ok(v)
    }
}

/// The DEFAULT of each column, NULL without one.
pub open spec fn defaults(cols: Seq<SColDef>) -> Res<Seq<SVal>>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Ok(Seq::empty())
    } else {
        match defaults(cols.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match cols.last().def {
                None => Ok(s.push(Val::Null)),
                Some(d) => match lit_val(d.lit, cols.last().ty) {
                    Err(e) => Err(e),
                    Ok(v) => Ok(s.push(v)),
                },
            },
        }
    }
}

pub open spec fn plain_cols(cols: Seq<SColDef>, ds: Seq<SVal>) -> Seq<SCol> {
    Seq::new(cols.len(), |i: int| SCol { name: cols[i].name, ty: cols[i].ty, not_null: has_con(cols[i], ColCon::NotNull), default: ds[i] })
}

/// The names in the PRIMARY KEY clauses.
pub open spec fn tab_pks(cons: Seq<STabCon>) -> Seq<Seq<Name>>
    decreases cons.len(),
{
    if cons.len() == 0 {
        Seq::empty()
    } else {
        let s = tab_pks(cons.drop_last());
        match cons.last() {
            STabCon::PrimaryKey(ns) => s.push(ns),
            _ => s,
        }
    }
}

/// The columns and the primary key.
pub open spec fn make_base(cols: Seq<SColDef>, pks: Seq<Seq<Name>>) -> Res<SSchema> {
    let own = col_pks(cols);
    if cols.len() > MAX_COLS {
        Err(SqlErr::TooMany)
    } else if !distinct_names(cols) {
        Err(SqlErr::DuplicateColumn)
    } else if own.len() + pks.len() != 1 || (pks.len() == 1 && pks[0].len() == 0) {
        Err(SqlErr::PrimaryKey)
    } else {
        match defaults(cols) {
            Err(e) => Err(e),
            Ok(ds) => key_cols(plain_cols(cols, ds), if pks.len() > 0 { pks[0] } else { own }),
        }
    }
}

/// The schema with the primary key `key`: its columns are NOT NULL.
pub open spec fn key_cols(pc: Seq<SCol>, key: Seq<Name>) -> Res<SSchema> {
    match bind_cols(scope_of(Seq::empty(), pc), key) {
        Err(e) => Err(e),
        Ok(k) => Ok(
            SSchema {
                cols: Seq::new(pc.len(), |i: int| SCol { not_null: pc[i].not_null || pos_of(k, i as usize) < k.len(), ..pc[i] }),
                pk: k,
                idx: Seq::empty(),
                checks: Seq::empty(),
                links: Seq::empty(),
                kids: Seq::empty(),
            },
        ),
    }
}

/// The columns that are UNIQUE themselves, then the UNIQUE clauses.
pub open spec fn col_uniqs(cols: Seq<SColDef>) -> Seq<Seq<Name>>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Seq::empty()
    } else {
        let s = col_uniqs(cols.drop_last());
        if has_con(cols.last(), ColCon::Unique) {
            s.push(seq![cols.last().name])
        } else {
            s
        }
    }
}

pub open spec fn tab_uniqs(cons: Seq<STabCon>) -> Seq<Seq<Name>>
    decreases cons.len(),
{
    if cons.len() == 0 {
        Seq::empty()
    } else {
        let s = tab_uniqs(cons.drop_last());
        match cons.last() {
            STabCon::Unique(ns) => s.push(ns),
            _ => s,
        }
    }
}

pub open spec fn decimal(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(48 + n) as u8]
    } else {
        decimal(n / 10).push((48 + n % 10) as u8)
    }
}

/// The index that keeps the `n`-th UNIQUE of a table, counted from 1: `unique_n`.
pub open spec fn uniq_name(n: nat) -> Name {
    b"unique_"@ + decimal(n)
}

/// A UNIQUE index for each of `us`.
pub open spec fn add_uniqs(sc: SSchema, us: Seq<Seq<Name>>) -> Res<SSchema>
    decreases us.len(),
{
    if us.len() == 0 {
        Ok(sc)
    } else {
        match add_uniqs(sc, us.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match make_index(s, Seq::empty(), uniq_name(us.len()), us.last(), true) {
                Err(e) => Err(e),
                Ok(x) => Ok(SSchema { idx: s.idx.push(x), ..s }),
            },
        }
    }
}

pub open spec fn make_schema(cols: Seq<SColDef>, cons: Seq<STabCon>) -> Res<SSchema> {
    match make_base(cols, tab_pks(cons)) {
        Err(e) => Err(e),
        Ok(sc) => match add_uniqs(sc, col_uniqs(cols) + tab_uniqs(cons)) {
            Err(e) => Err(e),
            Ok(sc) => add_checks(sc, col_checks(cols) + tab_checks(cons)),
        },
    }
}

/// The conditions among the constraints of a column.
pub open spec fn item_checks(cs: Seq<SColItem>) -> Seq<SExpr>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let s = item_checks(cs.drop_last());
        match cs.last() {
            SColItem::Check(e) => s.push(e),
            _ => s,
        }
    }
}

pub open spec fn def_checks(c: SColDef) -> Seq<SExpr> {
    item_checks(c.cons) + match c.def {
        Some(d) => item_checks(d.cons),
        None => Seq::empty(),
    }
}

/// The CHECKs of the columns, then the CHECK clauses.
pub open spec fn col_checks(cols: Seq<SColDef>) -> Seq<SExpr>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Seq::empty()
    } else {
        col_checks(cols.drop_last()) + def_checks(cols.last())
    }
}

pub open spec fn tab_checks(cons: Seq<STabCon>) -> Seq<SExpr>
    decreases cons.len(),
{
    if cons.len() == 0 {
        Seq::empty()
    } else {
        let s = tab_checks(cons.drop_last());
        match cons.last() {
            STabCon::Check(e) => s.push(e),
            _ => s,
        }
    }
}

/// The condition of a CHECK: over the columns of the table, without parameters, subqueries and aggregates.
pub open spec fn make_check(cols: Seq<SCol>, e: SExpr) -> Res<SRExpr> {
    match bind_as(e, Cx { scope: scope_of(Seq::empty(), cols), args: no_subs(Seq::empty()), group: None, cols: Seq::empty() }, Seq::empty(), Ty::Bool) {
        Err(e) => Err(e),
        Ok(b) => if check_wf(b.e, cols.len()) {
            Ok(b.e)
        } else {
            Err(SqlErr::Syntax)  // no text comes here
        },
    }
}

pub open spec fn add_checks(sc: SSchema, es: Seq<SExpr>) -> Res<SSchema>
    decreases es.len(),
{
    if es.len() == 0 {
        Ok(sc)
    } else {
        match add_checks(sc, es.drop_last()) {
            Err(e) => Err(e),
            Ok(s) => match make_check(sc.cols, es.last()) {
                Err(e) => Err(e),
                Ok(c) => Ok(SSchema { checks: s.checks.push(c), ..s }),
            },
        }
    }
}

// ==== CREATE INDEX and DROP INDEX ====

/// The place of the index `n`, or the number of indexes.
pub open spec fn ix_pos(idx: Seq<SIndex>, n: Name) -> int
    decreases idx.len(),
{
    if idx.len() == 0 {
        0
    } else if idx[0].name == n {
        0
    } else {
        1 + ix_pos(idx.skip(1), n)
    }
}

/// The definition of a new index on the table `table`.
pub open spec fn make_index(sc: SSchema, table: Name, name: Name, cols: Seq<Name>, uniq: bool) -> Res<SIndex> {
    if cols.len() == 0 {
        Err(SqlErr::Syntax)  // no text says this
    } else if name.len() > MAX_NAME {
        Err(SqlErr::TooMany)
    } else if ix_pos(sc.idx, name) < sc.idx.len() {
        Err(SqlErr::IndexExists)
    } else {
        match bind_cols(scope_of(table, sc.cols), cols) {
            Err(e) => Err(e),
            Ok(cs) => Ok(SIndex { name, cols: cs, uniq }),
        }
    }
}

// ==== statements ====

pub ghost enum SOut {
    /// CREATE and DROP.
    Done,
    /// INSERT, UPDATE, DELETE: how many rows.
    Count(nat),
    /// SELECT: column names and rows.
    Rows(Seq<Name>, Seq<SRow>),
    /// INSERT, UPDATE and DELETE with RETURNING: the same, of the rows that were changed.
    Returned(Seq<Name>, Seq<SRow>),
}

/// What the row `r` has where the parent has its primary key.
pub open spec fn link_key(l: SLink, r: SRow) -> SRow {
    l.cols.map_values(|c: usize| r[c as int])
}

/// `r` has a parent in `p`, or needs none as one of the columns is NULL.
pub open spec fn has_parent(l: SLink, r: SRow, p: STable) -> bool {
    has_null(link_key(l, r)) || has_key(p.schema, p.rows, link_key(l, r))
}

/// The foreign key `k` of the table `n`.
pub open spec fn link_at(db: SDb, n: Name, k: int) -> bool {
    db.dom().contains(n) && 0 <= k < db[n].schema.links.len()
}

/// Every row has the parents that its foreign keys name.
#[verifier::opaque]
pub open spec fn refs_ok(db: SDb) -> bool {
    forall|n: Name, k: int, i: int|
        #[trigger] link_at(db, n, k) && 0 <= i < db[n].rows.len() ==> has_parent(db[n].schema.links[k], #[trigger] db[n].rows[i], db[db[n].schema.links[k].table])
}

/// A foreign key fits the primary key that it names.
pub open spec fn link_fits(l: SLink, sc: SSchema, p: SSchema) -> bool {
    l.cols.len() == p.pk.len() && forall|k: int| 0 <= k < l.cols.len() ==> sc.cols[#[trigger] l.cols[k] as int].ty == p.cols[p.pk[k] as int].ty
}

/// The table `n` has a foreign key to `p`.
pub open spec fn links_to(sc: SSchema, p: Name) -> bool {
    exists|k: int| 0 <= k < sc.links.len() && (#[trigger] sc.links[k]).table == p
}

/// Each table has the tables that name it among its `kids`, and only those.
pub open spec fn kin(db: SDb) -> bool {
    &&& forall|n: Name, k: int| #[trigger] link_at(db, n, k) ==> {
        let l = db[n].schema.links[k];
        db.dom().contains(l.table) && link_fits(l, db[n].schema, db[l.table].schema) && db[l.table].schema.kids.contains(n)
    }
    &&& forall|p: Name, j: int|
        db.dom().contains(p) && 0 <= j < db[p].schema.kids.len() ==> db.dom().contains(#[trigger] db[p].schema.kids[j]) && links_to(
            db[db[p].schema.kids[j]].schema,
            p,
        )
    &&& forall|p: Name| #[trigger] db.dom().contains(p) ==> db[p].schema.kids.no_duplicates()
}

/// The tables hold together: what every statement keeps, beyond `db_wf`. (It is not a part of that, since between its writes a statement breaks
/// it.)
#[verifier::opaque]
pub open spec fn tied(db: SDb) -> bool {
    kin(db) && refs_ok(db)
}

// ON DELETE CASCADE

/// After at most `k` rounds the row `r` of `n` goes: one of its foreign keys with CASCADE names a row that is not there, or that goes before it.
pub open spec fn falls(db: SDb, n: Name, r: SRow, k: nat) -> bool
    decreases k,
{
    k > 0 && exists|i: int| #[trigger]
        link_at(db, n, i) && {
            let l = db[n].schema.links[i];
            let p = db[l.table];
            &&& l.act is Cascade
            &&& !has_null(link_key(l, r))
            &&& forall|j: int|
                0 <= j < p.rows.len() && key_of(p.schema, #[trigger] p.rows[j]) == link_key(l, r) ==> falls(db, l.table, p.rows[j], (k - 1) as nat)
        }
}

pub open spec fn doomed(db: SDb, n: Name, r: SRow) -> bool {
    exists|k: nat| #[trigger] falls(db, n, r, k)
}

/// The rows that a DELETE leaves, when its own have gone: all but those that go with their parents.
#[verifier::opaque]
pub open spec fn cut_down(db: SDb) -> SDb {
    Map::new(db.dom(), |n: Name| STable { schema: db[n].schema, rows: db[n].rows.filter(|r: SRow| !doomed(db, n, r)) })
}

/// The end of a DELETE: first CASCADE, then the check. How many rows it says are its own.
pub open spec fn settled(r: Res<(SDb, nat)>) -> Res<(SDb, nat)> {
    checked(
        match r {
            Err(e) => Err(e),
            Ok((d, n)) => Ok((cut_down(d), n)),
        },
    )
}

/// The end of an UPDATE, or of a DELETE.
pub open spec fn ended_as(update: bool, r: Res<(SDb, nat)>) -> Res<(SDb, nat)> {
    if update {
        checked(r)
    } else {
        settled(r)
    }
}

/// A foreign key is checked at the end of the statement, as the standard's NO ACTION.
pub open spec fn checked(r: Res<(SDb, nat)>) -> Res<(SDb, nat)> {
    match r {
        Err(e) => Err(e),
        Ok((d, n)) => if refs_ok(d) {
            Ok((d, n))
        } else {
            Err(SqlErr::ForeignKey)
        },
    }
}

pub open spec fn item_fks(n: Name, cs: Seq<SColItem>) -> Seq<(Seq<Name>, SFk)>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let s = item_fks(n, cs.drop_last());
        match cs.last() {
            SColItem::Refs(f) => s.push((seq![n], f)),
            _ => s,
        }
    }
}

pub open spec fn def_fks(c: SColDef) -> Seq<(Seq<Name>, SFk)> {
    item_fks(c.name, c.cons) + match c.def {
        Some(d) => item_fks(c.name, d.cons),
        None => Seq::empty(),
    }
}

pub open spec fn col_fks(cols: Seq<SColDef>) -> Seq<(Seq<Name>, SFk)>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Seq::empty()
    } else {
        col_fks(cols.drop_last()) + def_fks(cols.last())
    }
}

pub open spec fn tab_fks(cons: Seq<STabCon>) -> Seq<(Seq<Name>, SFk)>
    decreases cons.len(),
{
    if cons.len() == 0 {
        Seq::empty()
    } else {
        let s = tab_fks(cons.drop_last());
        match cons.last() {
            STabCon::Refs(ns, f) => s.push((ns, f)),
            _ => s,
        }
    }
}

/// The columns that a foreign key names in the table `p`.
pub open spec fn parent_cols(p: SSchema, f: SFk) -> Res<Seq<usize>> {
    if f.cols.len() == 0 {
        Ok(p.pk)
    } else {
        bind_cols(scope_of(f.table, p.cols), f.cols)
    }
}

/// Without ON DELETE it is as with NO ACTION.
pub open spec fn act_of(a: Option<FkAct>) -> FkAct {
    match a {
        Some(x) => x,
        None => FkAct::Keep,
    }
}

/// The foreign key `f` over the columns `ns` of the new table `name`, which it can name itself. It names the primary key of the other table,
/// in any order. There is no ON DELETE SET NULL yet.
pub open spec fn make_link(sc: SSchema, name: Name, ns: Seq<Name>, f: SFk, db: SDb) -> Res<SLink> {
    if act_of(f.act) is SetNull {
        Err(SqlErr::Syntax)
    } else if f.table != name && !db.dom().contains(f.table) {
        Err(SqlErr::NoSuchTable)
    } else {
        let p = if f.table == name {
            sc
        } else {
            db[f.table].schema
        };
        match bind_cols(scope_of(name, sc.cols), ns) {
            Err(e) => Err(e),
            Ok(cs) => match parent_cols(p, f) {
                Err(e) => Err(e),
                Ok(ps) => if !same_cols(ps, p.pk) {
                    Err(SqlErr::NoSuchIndex)
                } else if cs.len() != ps.len() {
                    Err(SqlErr::WrongCount)
                } else {
                    let l = SLink { table: f.table, cols: Seq::new(p.pk.len(), |k: int| cs[pos_of(ps, p.pk[k])]), act: act_of(f.act) };
                    if link_fits(l, sc, p) {
                        Ok(l)
                    } else {
                        Err(SqlErr::WrongType)
                    }
                },
            },
        }
    }
}

pub open spec fn add_links(sc: SSchema, name: Name, fs: Seq<(Seq<Name>, SFk)>, db: SDb) -> Res<SSchema>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Ok(sc)
    } else {
        match add_links(sc, name, fs.drop_last(), db) {
            Err(e) => Err(e),
            Ok(s) => match make_link(sc, name, fs.last().0, fs.last().1, db) {
                Err(e) => Err(e),
                Ok(l) => Ok(SSchema { links: s.links.push(l), ..s }),
            },
        }
    }
}

pub open spec fn with_kids(db: SDb, p: Name, kids: Seq<Name>) -> SDb {
    db.insert(p, STable { schema: SSchema { kids, ..db[p].schema }, rows: db[p].rows })
}

/// The tables that `ls` name have `n` among their kids.
pub open spec fn adopted(db: SDb, ls: Seq<SLink>, n: Name) -> SDb
    decreases ls.len(),
{
    if ls.len() == 0 {
        db
    } else {
        let d = adopted(db, ls.drop_last(), n);
        let p = ls.last().table;
        if d[p].schema.kids.contains(n) {
            d
        } else {
            with_kids(d, p, d[p].schema.kids.push(n))
        }
    }
}

pub open spec fn without(ns: Seq<Name>, n: Name) -> Seq<Name>
    decreases ns.len(),
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        let s = without(ns.drop_last(), n);
        if ns.last() == n {
            s
        } else {
            s.push(ns.last())
        }
    }
}

/// They have it no more.
pub open spec fn disowned(db: SDb, ls: Seq<SLink>, n: Name) -> SDb
    decreases ls.len(),
{
    if ls.len() == 0 {
        db
    } else {
        let d = disowned(db, ls.drop_last(), n);
        let p = ls.last().table;
        if d[p].schema.kids.contains(n) {
            with_kids(d, p, without(d[p].schema.kids, n))
        } else {
            d
        }
    }
}

/// The database with other rows in table `n`.
pub open spec fn with_rows(db: SDb, n: Name, rows: Seq<SRow>) -> SDb {
    db.insert(n, STable { schema: db[n].schema, rows })
}

/// The database with other indexes on table `n`.
pub open spec fn with_idx(db: SDb, n: Name, idx: Seq<SIndex>) -> SDb {
    db.insert(n, STable { schema: SSchema { idx, ..db[n].schema }, rows: db[n].rows })
}

// ==== ALTER TABLE ====

/// The column that `ALTER TABLE .. ADD COLUMN` gives a table with the columns `cols`. It can be neither PRIMARY KEY nor UNIQUE, and has no CHECK and no foreign key.
pub open spec fn new_col(cols: Seq<SCol>, c: SColDef) -> Res<SCol> {
    if cols.len() >= MAX_COLS {
        Err(SqlErr::TooMany)
    } else if exists|i: int| 0 <= i < cols.len() && (#[trigger] cols[i]).name == c.name {
        Err(SqlErr::DuplicateColumn)
    } else if has_con(c, ColCon::PrimaryKey) {
        Err(SqlErr::PrimaryKey)
    } else if has_con(c, ColCon::Unique) {
        Err(SqlErr::Unique)
    } else if def_checks(c).len() > 0 {
        Err(SqlErr::Check)
    } else if def_fks(c).len() > 0 {
        Err(SqlErr::ForeignKey)
    } else {
        match defaults(seq![c]) {
            Err(e) => Err(e),
            Ok(d) => Ok(SCol { name: c.name, ty: c.ty, not_null: has_con(c, ColCon::NotNull), default: d[0] }),
        }
    }
}

/// The rows there are can have the DEFAULT of `c`.
pub open spec fn can_fill(t: STable, c: SCol) -> bool {
    t.rows.len() == 0 || !(c.not_null && c.default is Null)
}

/// The table with the column `c` after its own; every row there is gets the DEFAULT.
pub open spec fn more_cols(t: STable, c: SCol) -> STable {
    STable { schema: SSchema { cols: t.schema.cols.push(c), ..t.schema }, rows: t.rows.map_values(|r: SRow| r.push(c.default)) }
}

/// CREATE TABLE.
pub open spec fn create_sem(name: Name, cols: Seq<SColDef>, cons: Seq<STabCon>, db: SDb) -> Res<SDb> {
    if db.dom().contains(name) {
        Err(SqlErr::TableExists)
    } else if name.len() > MAX_NAME {
        Err(SqlErr::TooMany)
    } else {
        match make_schema(cols, cons) {
            Err(e) => Err(e),
            Ok(sc) => match add_links(sc, name, col_fks(cols) + tab_fks(cons), db) {
                Err(e) => Err(e),
                Ok(schema) => Ok(adopted(db.insert(name, STable { schema, rows: Seq::empty() }), schema.links, name)),
            },
        }
    }
}

/// DROP TABLE.
pub open spec fn drop_sem(name: Name, db: SDb) -> Res<SDb> {
    if !db.dom().contains(name) {
        Err(SqlErr::NoSuchTable)
    } else if without(db[name].schema.kids, name).len() > 0 {
        Err(SqlErr::ForeignKey)
    } else {
        Ok(disowned(db, db[name].schema.links, name).remove(name))
    }
}

/// CREATE INDEX.
pub open spec fn create_index_sem(name: Name, table: Name, cols: Seq<Name>, uniq: bool, db: SDb) -> Res<SDb> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match make_index(db[table].schema, table, name, cols, uniq) {
            Err(e) => Err(e),
            Ok(x) => if !uniq_rows(x, db[table].rows) {
                Err(SqlErr::Unique)
            } else {
                Ok(with_idx(db, table, db[table].schema.idx.push(x)))
            },
        }
    }
}

/// DROP INDEX.
pub open spec fn drop_index_sem(name: Name, table: Name, db: SDb) -> Res<SDb> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        let idx = db[table].schema.idx;
        let i = ix_pos(idx, name);
        if i >= idx.len() {
            Err(SqlErr::NoSuchIndex)
        } else {
            Ok(with_idx(db, table, idx.remove(i)))
        }
    }
}

/// ALTER TABLE .. ADD COLUMN.
#[verifier::opaque]
pub open spec fn add_column_sem(table: Name, col: SColDef, db: SDb) -> Res<SDb> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match new_col(db[table].schema.cols, col) {
            Err(e) => Err(e),
            Ok(c) => if can_fill(db[table], c) {
                Ok(db.insert(table, more_cols(db[table], c)))
            } else {
                Err(SqlErr::NotNull)
            },
        }
    }
}

/// Where the column `n` is, or the number of columns.
pub open spec fn col_pos(cols: Seq<SCol>, n: Name) -> int
    decreases cols.len(),
{
    if cols.len() == 0 {
        0
    } else if cols[0].name == n {
        0
    } else {
        1 + col_pos(cols.skip(1), n)
    }
}

/// Column numbers once the column `p` is gone.
pub open spec fn less_col(cs: Seq<usize>, p: int) -> Seq<usize> {
    cs.map_values(|c: usize| if c > p { (c - 1) as usize } else { c })
}

/// The indexes that have not got the column `p`, once it is gone.
pub open spec fn less_idx(idx: Seq<SIndex>, p: int) -> Seq<SIndex>
    decreases idx.len(),
{
    if idx.len() == 0 {
        Seq::empty()
    } else {
        let l = less_idx(idx.drop_last(), p);
        let x = idx.last();
        if x.cols.contains(p as usize) {
            l
        } else {
            l.push(SIndex { cols: less_col(x.cols, p), ..x })
        }
    }
}

/// `e` reads the column `p`.
pub open spec fn reads_col(e: SRExpr, p: int) -> bool
    decreases e,
{
    match e {
        RExpr::Lit(_) => false,
        RExpr::Col(i) => i == p,
        RExpr::Not(x) | RExpr::Neg(x) | RExpr::IsNull(x) | RExpr::Fun(_, x) | RExpr::Among(x, _) => reads_col(*x, p),
        RExpr::Bin(_, l, r) | RExpr::Coalesce(l, r) => reads_col(*l, p) || reads_col(*r, p),
        RExpr::If(c, l, r) | RExpr::Fun3(_, c, l, r) => reads_col(*c, p) || reads_col(*l, p) || reads_col(*r, p),
    }
}

/// `e` over rows without the column `p`.
pub open spec fn less_expr(e: SRExpr, p: int) -> SRExpr
    decreases e,
{
    match e {
        RExpr::Lit(v) => RExpr::Lit(v),
        RExpr::Col(i) => RExpr::Col(if i > p { (i - 1) as usize } else { i }),
        RExpr::Not(x) => RExpr::Not(Box::new(less_expr(*x, p))),
        RExpr::Neg(x) => RExpr::Neg(Box::new(less_expr(*x, p))),
        RExpr::IsNull(x) => RExpr::IsNull(Box::new(less_expr(*x, p))),
        RExpr::Bin(o, l, r) => RExpr::Bin(o, Box::new(less_expr(*l, p)), Box::new(less_expr(*r, p))),
        RExpr::If(c, a, b) => RExpr::If(Box::new(less_expr(*c, p)), Box::new(less_expr(*a, p)), Box::new(less_expr(*b, p))),
        RExpr::Fun3(f, c, a, b) => RExpr::Fun3(f, Box::new(less_expr(*c, p)), Box::new(less_expr(*a, p)), Box::new(less_expr(*b, p))),
        RExpr::Coalesce(a, b) => RExpr::Coalesce(Box::new(less_expr(*a, p)), Box::new(less_expr(*b, p))),
        RExpr::Fun(f, x) => RExpr::Fun(f, Box::new(less_expr(*x, p))),
        RExpr::Among(x, vs) => RExpr::Among(Box::new(less_expr(*x, p)), vs),
    }
}

/// The CHECKs that do not read the column `p`, once it is gone.
pub open spec fn less_checks(cs: Seq<SRExpr>, p: int) -> Seq<SRExpr>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let l = less_checks(cs.drop_last(), p);
        if reads_col(cs.last(), p) {
            l
        } else {
            l.push(less_expr(cs.last(), p))
        }
    }
}

/// The table without its column `p`, which is not of the primary key. An index that has it goes too, and a CHECK that reads it, as in PostgreSQL.
/// A foreign key has the column `p`.
pub open spec fn linked(ls: Seq<SLink>, p: usize) -> bool {
    exists|i: int| 0 <= i < ls.len() && (#[trigger] ls[i]).cols.contains(p)
}

pub open spec fn less_links(ls: Seq<SLink>, p: int) -> Seq<SLink> {
    ls.map_values(|l: SLink| SLink { table: l.table, cols: less_col(l.cols, p), act: l.act })
}

pub open spec fn less_cols(t: STable, p: int) -> STable {
    let sc = t.schema;
    STable {
        schema: SSchema { cols: sc.cols.remove(p), pk: less_col(sc.pk, p), idx: less_idx(sc.idx, p), checks: less_checks(sc.checks, p), links: less_links(sc.links, p), kids: sc.kids },
        rows: t.rows.map_values(|r: SRow| r.remove(p)),
    }
}

pub open spec fn col_named(t: STable, p: int, n: Name) -> STable {
    let sc = t.schema;
    STable { schema: SSchema { cols: sc.cols.update(p, SCol { name: n, ..sc.cols[p] }), ..sc }, ..t }
}

/// ALTER TABLE, but for ADD COLUMN.
#[verifier::opaque]
pub open spec fn alter_sem(table: Name, act: SAlter, db: SDb) -> Res<SDb> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        let t = db[table];
        let cols = t.schema.cols;
        match act {
            SAlter::RenameTable(n) => if db.dom().contains(n) {
                Err(SqlErr::TableExists)
            } else if n.len() > MAX_NAME {
                Err(SqlErr::TooMany)
            } else if t.schema.links.len() > 0 || t.schema.kids.len() > 0 {
                Err(SqlErr::ForeignKey)
            } else {
                Ok(db.remove(table).insert(n, t))
            },
            SAlter::RenameColumn { word: _, from, to } => if col_pos(cols, from) >= cols.len() {
                Err(SqlErr::NoSuchColumn)
            } else if col_pos(cols, to) < cols.len() {
                Err(SqlErr::DuplicateColumn)
            } else {
                Ok(db.insert(table, col_named(t, col_pos(cols, from), to)))
            },
            SAlter::DropColumn { word: _, col } => if col_pos(cols, col) >= cols.len() {
                Err(SqlErr::NoSuchColumn)
            } else if t.schema.pk.contains(col_pos(cols, col) as usize) {
                Err(SqlErr::PrimaryKey)
            } else if linked(t.schema.links, col_pos(cols, col) as usize) {
                Err(SqlErr::ForeignKey)
            } else {
                Ok(db.insert(table, less_cols(t, col_pos(cols, col))))
            },
        }
    }
}

/// INSERT, with the number of rows.
pub open spec fn insert_sem(table: Name, cols: Seq<Name>, rows: Seq<Seq<SExpr>>, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match plan_insert(db[table], table, cols, rows, args) {
            Err(e) => Err(e),
            Ok(new) => match insert_all(db[table].schema, db[table].rows, new) {
                Err(e) => Err(e),
                Ok(rs) => Ok((with_rows(db, table, rs), new.len())),
            },
        }
    }
}

pub open spec fn insert_select_sem(table: Name, cols: Seq<Name>, q: SComp, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match plan_select(db[table].schema, table, cols, q, args, db) {
            Err(e) => Err(e),
            Ok(new) => match insert_all(db[table].schema, db[table].rows, new) {
                Err(e) => Err(e),
                Ok(rs) => Ok((with_rows(db, table, rs), new.len())),
            },
        }
    }
}

// ---- ON CONFLICT ----

pub open spec fn excluded_name() -> Name {
    b"excluded"@
}

/// The row `r` that an INSERT proposes, as a row of a query around that goes by the name `excluded`.
pub open spec fn beside(args: SArgs, sc: SSchema, r: SRow) -> SArgs {
    SArgs { outer: args.outer.push(SLevel { scope: scope_of(excluded_name(), sc.cols), row: r }), ..args }
}

/// The same columns in some order; `a` has none twice.
pub open spec fn same_cols(a: Seq<usize>, b: Seq<usize>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i])
}

/// At most one row can have given values in the columns `cs`: they are the primary key, or those of a UNIQUE index.
pub open spec fn unique_cols(sc: SSchema, cs: Seq<usize>) -> bool {
    same_cols(cs, sc.pk) || exists|k: int| 0 <= k < sc.idx.len() && (#[trigger] sc.idx[k]).uniq && same_cols(cs, sc.idx[k].cols)
}

/// The condition that a row has what `r` has in the columns `cs`.
pub open spec fn agrees(cs: Seq<usize>, r: SRow) -> SRExpr
    decreases cs.len(),
{
    if cs.len() == 0 {
        RExpr::Lit(Val::Bool(true))
    } else {
        RExpr::Bin(
            BinOp::And,
            Box::new(agrees(cs.drop_last(), r)),
            Box::new(RExpr::Bin(BinOp::Eq, Box::new(RExpr::Col(cs.last())), Box::new(RExpr::Lit(cell(r, cs.last() as int))))),
        )
    }
}

/// Checks ON CONFLICT before any row is there, for a proposed row of NULLs: what is wrong with it does not depend on the rows.
/// The columns that it names, if any.
#[verifier::opaque]
pub open spec fn bind_on(t: STable, name: Name, on: SOn, args: SArgs) -> Res<Option<Seq<usize>>> {
    if on.cols.len() == 0 {
        if on.act is Nothing {
            Ok(None)
        } else {
            Err(SqlErr::NoSuchIndex)
        }
    } else {
        match bind_cols(scope_of(name, t.schema.cols), on.cols) {
            Err(e) => Err(e),
            Ok(cs) => if !unique_cols(t.schema, cs) {
                Err(SqlErr::NoSuchIndex)
            } else {
                match on.act {
                    SOnAct::Nothing => Ok(Some(cs)),
                    SOnAct::Update { sets, wher } => match bind_update(
                        t,
                        name,
                        sets,
                        wher,
                        beside(args, t.schema, Seq::new(t.schema.cols.len(), |i: int| Val::Null)),
                    ) {
                        Err(e) => Err(e),
                        Ok(_) => Ok(Some(cs)),
                    },
                }
            },
        }
    }
}

/// An empty row for each row that meets the condition `k`.
pub open spec fn matching(k: SRExpr, rows: Seq<SRow>) -> Acc {
    collect(SStage { pred: k, out: Seq::empty(), cap: None }, rows)
}

/// A row is in the way of the proposed row `r`. DO UPDATE is the UPDATE of the row that has `r`'s values in the columns `cs`.
pub open spec fn in_the_way(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Res<(Seq<SRow>, nat)> {
    match cs {
        None => Ok((t.rows, 0)),
        Some(cs) => match matching(agrees(cs, r), t.rows) {
            Err(e) => Err(e),
            Ok(v) => if v.len() == 0 {
                Err(SqlErr::Unique)
            } else {
                match act {
                    SOnAct::Nothing => Ok((t.rows, 0)),
                    SOnAct::Update { sets, wher } => match bind_update(t, name, sets, wher, beside(args, t.schema, r)) {
                        Err(e) => Err(e),
                        Ok((w, out)) => run_update(t, RExpr::Bin(BinOp::And, Box::new(agrees(cs, r)), Box::new(w)), out),
                    },
                }
            },
        },
    }
}

/// One proposed row: the rows after it, and the number of rows written.
pub open spec fn up_step(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Res<(Seq<SRow>, nat)> {
    match check_new(t.schema, r) {
        Err(e) => Err(e),
        Ok(_) => if taken(t.schema, t.rows, r) {
            in_the_way(t, name, r, act, cs, args)
        } else {
            Ok((insert_key(t.schema, t.rows, r), 1))
        },
    }
}

/// The proposed rows one by one, each with the table as those before it left it. Counted are those that wrote.
#[verifier::opaque]
pub open spec fn up_all(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Res<(Seq<SRow>, nat)>
    decreases new.len(),
{
    if new.len() == 0 {
        Ok((t.rows, 0))
    } else {
        match up_step(t, name, new[0], act, cs, args) {
            Err(e) => Err(e),
            Ok((rs, k)) => match up_all(STable { schema: t.schema, rows: rs }, name, new.skip(1), act, cs, args) {
                Err(e) => Err(e),
                Ok((rs, n)) => Ok((rs, n + if k > 0 { 1nat } else { 0nat })),
            },
        }
    }
}

/// The rows that one proposed row puts in: itself, or the new ones of the UPDATE.
pub open spec fn step_wrote(t: STable, name: Name, r: SRow, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Seq<SRow> {
    if !taken(t.schema, t.rows, r) {
        seq![r]
    } else {
        match (cs, act) {
            (Some(cs), SOnAct::Update { sets, wher }) => match bind_update(t, name, sets, wher, beside(args, t.schema, r)) {
                Err(_) => Seq::empty(),
                Ok((w, out)) => match collect(
                    SStage { pred: RExpr::Bin(BinOp::And, Box::new(agrees(cs, r)), Box::new(w)), out, cap: None },
                    t.rows,
                ) {
                    Err(_) => Seq::empty(),
                    Ok(v) => v,
                },
            },
            _ => Seq::empty(),
        }
    }
}

/// The rows that `up_all` puts in, in the order of the proposed ones.
#[verifier::opaque]
pub open spec fn up_wrote(t: STable, name: Name, new: Seq<SRow>, act: SOnAct, cs: Option<Seq<usize>>, args: SArgs) -> Seq<SRow>
    decreases new.len(),
{
    if new.len() == 0 {
        Seq::empty()
    } else {
        match up_step(t, name, new[0], act, cs, args) {
            Err(_) => Seq::empty(),
            Ok((rs, _)) => step_wrote(t, name, new[0], act, cs, args) + up_wrote(
                STable { schema: t.schema, rows: rs },
                name,
                new.skip(1),
                act,
                cs,
                args,
            ),
        }
    }
}

/// The table that an INSERT names.
pub open spec fn into_table(src: SStmt) -> Name {
    match src {
        SStmt::Insert { table, .. } => table,
        SStmt::InsertSelect { table, .. } => table,
        _ => Seq::empty(),
    }
}

/// The rows that an INSERT proposes.
#[verifier::opaque]
pub open spec fn proposed(src: SStmt, args: SArgs, db: SDb) -> Res<Seq<SRow>> {
    match src {
        SStmt::Insert { table, cols, rows } => plan_insert(db[table], table, cols, rows, args),
        SStmt::InsertSelect { table, cols, q } => plan_select(db[table].schema, table, cols, q, args, db),
        _ => Err(SqlErr::Syntax),
    }
}

#[verifier::opaque]
pub open spec fn upsert_sem(src: SStmt, on: SOn, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    let n = into_table(src);
    if !db.dom().contains(n) {
        Err(SqlErr::NoSuchTable)
    } else {
        match bind_on(db[n], n, on, args) {
            Err(e) => Err(e),
            Ok(cs) => match proposed(src, args, db) {
                Err(e) => Err(e),
                Ok(new) => match up_all(db[n], n, new, on.act, cs, args) {
                    Err(e) => Err(e),
                    Ok((rs, k)) => Ok((with_rows(db, n, rs), k)),
                },
            },
        }
    }
}

/// SELECT: the names of the columns, and the rows.
pub open spec fn select_sem(q: SComp, args: SArgs, db: SDb) -> Res<(Seq<Name>, Seq<SRow>)> {
    match comp_rows(q, None, args, db) {
        Err(e) => Err(e),
        Ok((b, rs)) => Ok((b.names, rs)),
    }
}

/// UPDATE, with the number of rows.
pub open spec fn update_sem(table: Name, sets: Seq<SSetItem>, wher: Option<SExpr>, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match bind_update(db[table], table, sets, wher, args) {
            Err(e) => Err(e),
            Ok((pred, out)) => match run_update(db[table], pred, out) {
                Err(e) => Err(e),
                Ok((rs, n)) => Ok((with_rows(db, table, rs), n)),
            },
        }
    }
}

/// DELETE, with the number of rows.
#[verifier::opaque]
pub open spec fn delete_sem(table: Name, wher: Option<SExpr>, args: SArgs, db: SDb) -> Res<(SDb, nat)> {
    if !db.dom().contains(table) {
        Err(SqlErr::NoSuchTable)
    } else {
        match bind_cond(
            wher,
            Cx { scope: scope_of(table, db[table].schema.cols), args, group: None, cols: Seq::empty() },
            Seq::empty(),
        ) {
            Err(e) => Err(e),
            Ok(w) => match run_delete(db[table], w.e) {
                Err(e) => Err(e),
                Ok((rs, n)) => Ok((with_rows(db, table, rs), n)),
            },
        }
    }
}

pub open spec fn out_done(r: Res<SDb>) -> Res<(SDb, SOut)> {
    match r {
        Err(e) => Err(e),
        Ok(d) => Ok((d, SOut::Done)),
    }
}

pub open spec fn out_count(r: Res<(SDb, nat)>) -> Res<(SDb, SOut)> {
    match r {
        Err(e) => Err(e),
        Ok((d, n)) => Ok((d, SOut::Count(n))),
    }
}

/// The meaning of a statement without subqueries, or of one whose subqueries have been run. An error changes nothing. `cases.rs` opens it one kind at a time. (Two kinds are opaque,
/// so that a proof about statements in general is not led into them.)
pub open spec fn sem_one(s: SStmt, args: SArgs, db: SDb) -> Res<(SDb, SOut)> {
    match s {
        SStmt::Create { name, cols, cons } => out_done(create_sem(name, cols, cons, db)),
        SStmt::Drop { name } => out_done(drop_sem(name, db)),
        SStmt::CreateIndex { name, table, cols, uniq } => out_done(create_index_sem(name, table, cols, uniq, db)),
        SStmt::DropIndex { name, table } => out_done(drop_index_sem(name, table, db)),
        SStmt::AddColumn { table, word: _, col } => out_done(add_column_sem(table, col, db)),
        SStmt::Alter { table, act } => out_done(alter_sem(table, act, db)),
        SStmt::Insert { table, cols, rows } => out_count(checked(insert_sem(table, cols, rows, args, db))),
        SStmt::InsertSelect { table, cols, q } => out_count(checked(insert_select_sem(table, cols, q, args, db))),
        SStmt::Upsert { src, on } => out_count(checked(upsert_sem(*src, on, args, db))),
        SStmt::Select(q) => match select_sem(q, args, db) {
            Err(e) => Err(e),
            Ok((names, rs)) => Ok((db, SOut::Rows(names, rs))),
        },
        SStmt::Update { table, sets, wher } => out_count(
            checked(
                if any_waits(args.subs) {
                    each_sem(table, Some(sets), wher, args, db)
                } else {
                    update_sem(table, sets, wher, args, db)
                },
            ),
        ),
        SStmt::Delete { table, wher } => out_count(
            settled(
                if any_waits(args.subs) {
                    each_sem(table, None, wher, args, db)
                } else {
                    delete_sem(table, wher, args, db)
                },
            ),
        ),
        SStmt::Begin | SStmt::Commit | SStmt::Rollback => Err(SqlErr::TxnControl),
        SStmt::With { .. } | SStmt::IfNeeded { .. } | SStmt::Returning { .. } => Err(SqlErr::Syntax),
    }
}

// ---- RETURNING ----

/// The table whose rows a statement changes.
pub open spec fn changed_table(s: SStmt) -> Name {
    match s {
        SStmt::Update { table, .. } => table,
        SStmt::Delete { table, .. } => table,
        SStmt::Upsert { src, .. } => into_table(*src),
        _ => into_table(s),
    }
}

/// The rows that a statement puts into its table; those that DELETE takes out.
#[verifier::opaque]
pub open spec fn touched(s: SStmt, args: SArgs, db: SDb) -> Res<Seq<SRow>> {
    let t = db[changed_table(s)];
    match s {
        SStmt::Update { table, sets, wher } => if any_waits(args.subs) {
            match each_changes(t, table, Some(sets), wher, args, db) {
                Err(e) => Err(e),
                Ok((new, gone)) => Ok(new),
            }
        } else { match bind_update(t, table, sets, wher, args) {
            Err(e) => Err(e),
            Ok((pred, out)) => collect(SStage { pred, out, cap: None }, t.rows),
        } },
        SStmt::Delete { table, wher } => if any_waits(args.subs) {
            match each_changes(t, table, None, wher, args, db) {
                Err(e) => Err(e),
                Ok((new, gone)) => Ok(gone),
            }
        } else { match bind_cond(
            wher,
            Cx { scope: scope_of(table, t.schema.cols), args, group: None, cols: Seq::empty() },
            Seq::empty(),
        ) {
            Err(e) => Err(e),
            Ok(w) => match collect(SStage { pred: w.e, out: Seq::empty(), cap: None }, t.rows) {
                Err(e) => Err(e),
                Ok(_) => Ok(t.rows.filter(|r: SRow| is_hit(w.e, r))),
            },
        } },
        SStmt::Upsert { src, on } => match bind_on(t, into_table(*src), on, args) {
            Err(e) => Err(e),
            Ok(cs) => match proposed(*src, args, db) {
                Err(e) => Err(e),
                Ok(new) => match up_all(t, into_table(*src), new, on.act, cs, args) {
                    Err(e) => Err(e),
                    Ok(_) => Ok(up_wrote(t, into_table(*src), new, on.act, cs, args)),
                },
            },
        },
        _ => proposed(s, args, db),
    }
}

/// The columns after RETURNING, of a table with the columns `sc`.
pub open spec fn bind_back(items: Seq<SItem>, sc: Scope, args: SArgs) -> Res<SOutList> {
    let l = SOutList { es: Seq::empty(), tys: Seq::empty(), names: Seq::empty(), aggs: Seq::empty() };
    if items.len() == 0 {
        Ok(star_items(sc, l))
    } else {
        bind_items(items, Cx { scope: sc, args, group: None, cols: Seq::empty() }, l)
    }
}

/// What RETURNING gives, for a statement whose table there is: one row for each that it changes.
pub open spec fn given_back(s: SStmt, items: Seq<SItem>, args: SArgs, db: SDb) -> Res<(Seq<Name>, Seq<SRow>)> {
    let n = changed_table(s);
    match bind_back(items, scope_of(n, db[n].schema.cols), args) {
        Err(e) => Err(e),
        Ok(l) => match touched(s, args, db) {
            Err(e) => Err(e),
            Ok(rs) => match collect(SStage { pred: always(), out: l.es, cap: None }, rs) {
                Err(e) => Err(e),
                Ok(out) => Ok((l.names, out)),
            },
        },
    }
}

/// The statement does what it does without RETURNING, but answers with the rows. A row that cannot be
/// given back is an error like one that cannot be written.
#[verifier::opaque]
pub open spec fn returning_sem(s: SStmt, items: Seq<SItem>, args: SArgs, db: SDb) -> Res<(SDb, SOut)> {
    if !gives_back(s) {
        Err(SqlErr::Syntax)
    } else if !db.dom().contains(changed_table(s)) {
        Err(SqlErr::NoSuchTable)
    } else {
        match given_back(s, items, args, db) {
            Err(e) => Err(e),
            Ok((ns, rs)) => match sem_one(s, args, db) {
                Err(e) => Err(e),
                Ok((d, _)) => Ok((d, SOut::Returned(ns, rs))),
            },
        }
    }
}

/// A statement once its subqueries are run.
pub open spec fn sem_main(s: SStmt, args: SArgs, db: SDb) -> Res<(SDb, SOut)> {
    match s {
        SStmt::Returning { stmt: main, items } => returning_sem(*main, items, args, db),
        _ => sem_one(s, args, db),
    }
}

// ---- subqueries ----

/// A statement with subqueries: they are run, and then it is.
pub open spec fn sem_with(subs: Seq<SSubQ>, main: SStmt, params: Seq<SVal>, db: SDb) -> Res<(SDb, SOut)> {
    match known_subs(subs, params, db) {
        Err(e) => Err(e),
        Ok(v) => sem_main(main, top_args(params, v), db),
    }
}

/// The error says that there is nothing to do: what is to be made is there, or what is to go is not.
pub open spec fn needless(s: SStmt, e: SqlErr) -> bool {
    match s {
        SStmt::Create { .. } => e is TableExists,
        SStmt::CreateIndex { .. } => e is IndexExists,
        SStmt::Drop { .. } => e is NoSuchTable,
        SStmt::DropIndex { .. } => e is NoSuchIndex,
        _ => false,
    }
}

/// `IF [NOT] EXISTS`: a statement that fails for no more than that is done.
pub open spec fn if_needed(s: SStmt, r: Res<(SDb, SOut)>, db: SDb) -> Res<(SDb, SOut)> {
    match r {
        Err(e) if needless(s, e) => Ok((db, SOut::Done)),
        _ => r,
    }
}

/// The meaning of a statement with the parameters `params`, on the database `db`. All of it, subqueries too, sees `db` as it was.
pub open spec fn sem(s: SStmt, params: Seq<SVal>, db: SDb) -> Res<(SDb, SOut)> {
    match s {
        SStmt::With { subs, main } => sem_with(subs, *main, params, db),
        SStmt::IfNeeded { stmt: main } => if_needed(*main, sem_one(*main, no_subs(params), db), db),
        _ => sem_main(s, no_subs(params), db),
    }
}

} // verus!
