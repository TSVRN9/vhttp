//! A file from elsewhere as a SQL database: `dbkv::session::adopt`, which is proved, and around it what need not be: this reads the entries of the file as well as
//! it can and has a new database, the model, make the same tables with ordinary statements. If something is misread here, or the file holds anything but tables, the two are not the
//! same and the file is refused. Also the schema of a database as SQL, read the same way.
use crate::backup::{why, Source};
use crate::files::{at, device, log_like, opened, Draft, FileSql, Size};
use crate::count::Tallies;
use crate::shell::literal;
use db_disk::disk::Disk;
use db_query::ast::BinOp;
use db_query::grammar::MAX_DEPTH;
use db_query::schema::CExpr;
use db_query::sem::{Fun, Fun3, RExpr};
use db_query::val::{Val, Value};
use dbkv::api::Database;
use dbkv::copy::Stop;
use dbkv::session::adopt::Strange;
use dbkv::session::{Fail, Sql};
use dbpager::tree::MOST;
use dbpager::vol::{parts, MAX_LOG};
use dbspec::seams::DbError;
use std::collections::HashMap;
use std::os::unix::fs::MetadataExt;
use std::path::Path;

/// The values that `db_query::codec` wrote; `None` if it did not.
fn values(mut b: &[u8]) -> Option<Vec<Value>> {
    let mut r = Vec::new();
    while let Some((&tag, rest)) = b.split_first() {
        b = rest;
        r.push(match tag {
            1 => Val::Null,
            2 => {
                let (&x, rest) = b.split_first()?;
                b = rest;
                Val::Bool(x == 1)
            }
            3 => {
                let (n, rest) = b.split_first_chunk::<8>()?;
                b = rest;
                Val::Int((u64::from_be_bytes(*n) ^ 1 << 63) as i64)
            }
            4 => {
                let mut t = Vec::new();
                loop {
                    let n = b.iter().position(|&c| c == 0)?;
                    t.extend(&b[..n]);
                    let end = *b.get(n + 1)?;
                    b = &b[n + 2..];
                    match end {
                        1 => break,
                        255 => t.push(0),
                        _ => return None,
                    }
                }
                Val::Text(t)
            }
            _ => return None,
        });
    }
    Some(r)
}

fn quoted(name: &[u8], out: &mut Vec<u8>) {
    out.push(b'"');
    for &c in name {
        out.extend(std::iter::repeat_n(c, 1 + (c == b'"') as usize));
    }
    out.push(b'"');
}

/// `(a, b)`
fn list<'a>(names: impl Iterator<Item = &'a Vec<u8>>, out: &mut Vec<u8>) {
    out.push(b'(');
    for (i, n) in names.enumerate() {
        if i > 0 {
            out.extend(b", ");
        }
        quoted(n, out);
    }
    out.push(b')');
}

/// The operators of an expression, each at its code (`db_query::layout::op_code`).
const OPS: [BinOp; 20] = [
    BinOp::Or, BinOp::And, BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge, BinOp::Like, BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div,
    BinOp::Rem, BinOp::Comma, BinOp::Then, BinOp::When, BinOp::Else, BinOp::Cat, BinOp::As,
];

const FUNS: [Fun; 10] =
    [Fun::Abs, Fun::Length, Fun::Lower, Fun::Upper, Fun::Trim, Fun::Ltrim, Fun::Rtrim, Fun::ToText, Fun::ToInt, Fun::ToBool];

const FUNS3: [Fun3; 3] = [Fun3::Substr, Fun3::Replace, Fun3::NullIf];

/// How strongly it binds and how it is written; `None` for what only separates.
fn op(o: BinOp) -> Option<(u8, &'static [u8])> {
    Some(match o {
        BinOp::Or => (1, b" OR "),
        BinOp::And => (2, b" AND "),
        BinOp::Eq => (4, b" = "),
        BinOp::Ne => (4, b" <> "),
        BinOp::Lt => (4, b" < "),
        BinOp::Le => (4, b" <= "),
        BinOp::Gt => (4, b" > "),
        BinOp::Ge => (4, b" >= "),
        BinOp::Like => (4, b" LIKE "),
        BinOp::Add => (5, b" + "),
        BinOp::Sub => (5, b" - "),
        BinOp::Cat => (5, b" || "),
        BinOp::Mul => (6, b" * "),
        BinOp::Div => (6, b" / "),
        BinOp::Rem => (6, b" % "),
        BinOp::Comma | BinOp::Then | BinOp::When | BinOp::Else | BinOp::As => return None,
    })
}

/// Reads an expression (`db_query::layout::expr_row`) no higher than `h`. Its text could be no higher, so what is refused is not ours.
fn expr(it: &mut Iter, h: u32) -> Option<CExpr> {
    let h = h.checked_sub(1)?;
    let Val::Int(code) = it.next()? else { return None };
    let part = |it: &mut Iter| expr(it, h).map(Box::new);
    Some(match *code {
        0 => RExpr::Lit(copy(it.next()?)),
        1 => RExpr::Col(int(it)?.try_into().ok()?),
        2 => RExpr::Not(part(it)?),
        3 => RExpr::Neg(part(it)?),
        4 => RExpr::IsNull(part(it)?),
        5 => RExpr::If(part(it)?, part(it)?, part(it)?),
        6 => RExpr::Coalesce(part(it)?, part(it)?),
        n @ 10..20 => RExpr::Fun(FUNS[n as usize - 10], part(it)?),
        n @ 20..40 => RExpr::Bin(OPS[n as usize - 20], part(it)?, part(it)?),
        n @ 50..53 => RExpr::Fun3(FUNS3[n as usize - 50], part(it)?, part(it)?, part(it)?),
        _ => return None,
    })
}

/// Writes `e`, in parentheses if it binds less strongly than `at`.
fn written(e: &CExpr, at: u8, cols: &[Vec<u8>], out: &mut Vec<u8>) -> Option<()> {
    let level = match e {
        RExpr::Bin(o, ..) => op(*o)?.0,
        RExpr::Not(_) => 3,
        RExpr::IsNull(_) => 4,
        RExpr::Neg(_) | RExpr::Lit(Val::Int(i64::MIN..0)) => 7,
        _ => 8,
    };
    if level < at {
        out.push(b'(');
    }
    let call = |name: &[u8], args: &[&CExpr], end: &[u8], out: &mut Vec<u8>| {
        out.extend(name);
        for (i, a) in args.iter().enumerate() {
            out.extend(if i > 0 { &b", "[..] } else { b"(" });
            written(a, 1, cols, out)?;
        }
        out.extend(end);
        Some(())
    };
    match e {
        RExpr::Lit(v) => out.extend(literal(v)),
        RExpr::Col(i) => quoted(cols.get(*i)?, out),
        RExpr::Not(x) => {
            out.extend(b"NOT ");
            written(x, 3, cols, out)?;
        }
        // two signs without a space are a comment
        RExpr::Neg(x) => {
            out.extend(b"- ");
            written(x, 7, cols, out)?;
        }
        RExpr::IsNull(x) => {
            written(x, 4, cols, out)?;
            out.extend(b" IS NULL");
        }
        RExpr::Bin(o, l, r) => {
            let (n, text) = op(*o)?;
            // a comparison is no operand of another
            written(l, n + (n == 4) as u8, cols, out)?;
            out.extend(text);
            written(r, n + 1, cols, out)?;
        }
        RExpr::If(c, a, b) => {
            // one CASE for a chain, which would be too deep as one in another
            let (mut c, mut a, mut b) = (c, a, b);
            out.extend(b"CASE");
            loop {
                out.extend(b" WHEN ");
                written(c, 1, cols, out)?;
                out.extend(b" THEN ");
                written(a, 1, cols, out)?;
                let RExpr::If(c2, a2, b2) = &**b else { break };
                (c, a, b) = (c2, a2, b2);
            }
            out.extend(b" ELSE ");
            written(b, 1, cols, out)?;
            out.extend(b" END");
        }
        RExpr::Coalesce(a, b) => {
            let (mut a, mut args) = (&**a, vec![&**b]);
            while let RExpr::Coalesce(x, y) = a {
                args.push(y);
                a = x;
            }
            args.push(a);
            args.reverse();
            call(b"COALESCE", &args, b")", out)?;
        }
        RExpr::Fun(f, x) => {
            let (name, end) = match f {
                Fun::Abs => ("ABS", ")"),
                Fun::Length => ("LENGTH", ")"),
                Fun::Lower => ("LOWER", ")"),
                Fun::Upper => ("UPPER", ")"),
                Fun::Trim => ("TRIM", ")"),
                Fun::Ltrim => ("LTRIM", ")"),
                Fun::Rtrim => ("RTRIM", ")"),
                Fun::ToText => ("CAST", " AS TEXT)"),
                Fun::ToInt => ("CAST", " AS INT)"),
                Fun::ToBool => ("CAST", " AS BOOL)"),
            };
            call(name.as_bytes(), &[x], end.as_bytes(), out)?;
        }
        RExpr::Fun3(f, a, b, c) => match f {
            Fun3::Substr => call(b"SUBSTR", &[a, b, c], b")", out)?,
            Fun3::Replace => call(b"REPLACE", &[a, b, c], b")", out)?,
            Fun3::NullIf => call(b"NULLIF", &[a, b], b")", out)?,
        },
        RExpr::Among(..) => return None,
    }
    if level < at {
        out.push(b')');
    }
    Some(())
}

type Iter<'a> = std::slice::Iter<'a, Value>;

fn int(it: &mut Iter) -> Option<i64> {
    match it.next()? {
        Val::Int(i) => Some(*i),
        _ => None,
    }
}

fn text(it: &mut Iter) -> Option<Vec<u8>> {
    match it.next()? {
        Val::Text(t) => Some(t.clone()),
        _ => None,
    }
}

/// `n` numbers of columns, as names.
fn named(it: &mut Iter, n: i64, cols: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
    (0..n).map(|_| cols.get(usize::try_from(int(it)?).ok()?).cloned()).collect()
}

/// What a schema's row says.
struct Table {
    name: Vec<u8>,
    /// It and its indexes.
    sql: Vec<Vec<u8>>,
    pk: Vec<usize>,
    /// The tables that it refers to.
    parents: Vec<Vec<u8>>,
    /// The columns of its foreign keys to itself, each in the order of the primary key.
    own: Vec<Vec<usize>>,
    /// The tables that refer to it, the oldest first.
    kids: Vec<Vec<u8>>,
}

/// The table `name`, whose schema the store has as `row` (`db_query::layout::schema_row`).
fn table(name: &[u8], row: &[Value]) -> Option<Table> {
    let it = &mut row.iter();
    let mut s = b"CREATE TABLE ".to_vec();
    quoted(name, &mut s);
    s.extend(b" (");
    let mut cols = Vec::new();
    for _ in 0..int(it)? {
        cols.push(text(it)?);
        let (code, rest) = (int(it)?, it.next()?);
        quoted(cols.last()?, &mut s);
        s.extend(match code % 10 {
            0 => &b" BOOL"[..],
            1 => b" INT",
            2 => b" TEXT",
            _ => return None,
        });
        if code >= 20 || code < 10 && matches!(rest, Val::Bool(true)) {
            s.extend(b" NOT NULL");
        }
        if code >= 10 {
            s.extend(b" DEFAULT ");
            s.extend(literal(rest));
        }
        s.extend(b", ");
    }
    let n = int(it)?;
    let key = named(it, n, &cols)?;
    s.extend(b"PRIMARY KEY ");
    list(key.iter(), &mut s);
    let at = |ns: &[Vec<u8>]| ns.iter().map(|n| cols.iter().position(|c| c == n)).collect::<Option<Vec<usize>>>();
    let mut t = Table { name: name.into(), sql: Vec::new(), pk: at(&key)?, parents: Vec::new(), own: Vec::new(), kids: Vec::new() };
    while let Some(first) = it.next() {
        match first {
            Val::Text(index) => {
                let n = int(it)?;
                let mut s = if n < 0 { b"CREATE UNIQUE INDEX ".to_vec() } else { b"CREATE INDEX ".to_vec() };
                quoted(index, &mut s);
                s.extend(b" ON ");
                quoted(name, &mut s);
                s.push(b' ');
                list(named(it, if n < 0 { -1 - n } else { n }, &cols)?.iter(), &mut s);
                t.sql.push(s);
            }
            Val::Bool(true) => {
                s.extend(b", CHECK (");
                written(&expr(it, MAX_DEPTH)?, 1, &cols, &mut s)?;
                s.push(b')');
            }
            Val::Bool(false) => {
                let parent = text(it)?;
                let n = int(it)?;
                let from = named(it, n, &cols)?;
                s.extend(b", FOREIGN KEY ");
                list(from.iter(), &mut s);
                s.extend(b" REFERENCES ");
                quoted(&parent, &mut s);
                match it.as_slice().first() {
                    Some(Val::Int(1)) => {
                        it.next();
                        s.extend(b" ON DELETE CASCADE");
                    }
                    Some(Val::Int(_)) => return None,
                    _ => {}
                }
                if parent == name {
                    t.own.push(at(&from)?);
                } else {
                    t.parents.push(parent);
                }
            }
            Val::Null => t.kids.push(text(it)?),
            Val::Int(_) => return None,
        }
    }
    s.push(b')');
    t.sql.insert(0, s);
    Some(t)
}

/// In an order in which they can have been made: a table after those that it refers to, and those that refer to one table as that one lists them.
fn ordered(mut ts: Vec<Table>) -> Option<Vec<Table>> {
    let mut before: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    for t in &ts {
        before.extend(t.parents.iter().map(|p| (p.clone(), t.name.clone())));
        before.extend(t.kids.windows(2).map(|w| (w[0].clone(), w[1].clone())));
    }
    let mut out = Vec::new();
    while !ts.is_empty() {
        let i = ts.iter().position(|t| before.iter().all(|(_, n)| *n != t.name))?;
        let t = ts.remove(i);
        before.retain(|(p, _)| *p != t.name);
        out.push(t);
    }
    Some(out)
}

const STRANGE: &str = "it holds something that no table has";

/// What a key of schemas and rows says: the table, and whether it is a row's.
fn place(k: &[u8]) -> Option<(Vec<u8>, bool)> {
    // two values, and the row's primary key
    let end = 2 + k.get(2..)?.windows(2).position(|w| *w == [0, 1])? + 2;
    match values(&k[..end])?.as_slice() {
        [Val::Bool(row), Val::Text(t)] => Some((t.clone(), *row)),
        _ => None,
    }
}

/// What the keys of the rows of `table` begin with (`db_query::layout::row_key`).
fn rows_at(table: &[u8]) -> Vec<u8> {
    let mut k = vec![2, 1, 4];
    for &c in table {
        k.push(c);
        if c == 0 {
            k.push(255);
        }
    }
    k.extend([0, 1]);
    k
}

/// Reads `src` from `from` on, some entries at a time, until `f` says that it is enough.
fn each<S: Source>(src: &mut S, from: Vec<u8>, mut f: impl FnMut(&[u8], &[u8]) -> Result<bool, Replay>) -> Result<(), Replay> {
    let mut snap = src.begin().map_err(Replay::No)?;
    let mut from = from;
    let r = 'all: loop {
        match src.rows(&mut snap, &from, 1000) {
            Err(e) => break Err(Replay::No(why(Stop::Source(e)))),
            Ok((rows, next)) => {
                for (k, v) in &rows {
                    match f(k, v) {
                        Ok(true) => {}
                        Ok(false) => break 'all Ok(()),
                        Err(e) => break 'all Err(e),
                    }
                }
                match next {
                    Some(k) => from = k,
                    None => break Ok(()),
                }
            }
        }
    };
    src.end(snap).map_err(|e| Replay::No(why(Stop::Source(e))))?;
    r
}

fn strange() -> Replay {
    Replay::No(STRANGE.into())
}

fn tables<S: Source>(src: &mut S) -> Result<Vec<Table>, Replay> {
    let mut all = Vec::new();
    // the entries of indexes come before
    each(src, vec![2], |k, v| match place(k) {
        Some((t, false)) => {
            all.push(values(v).and_then(|r| table(&t, &r)).ok_or_else(strange)?);
            Ok(true)
        }
        Some(_) => Ok(false),
        None => Err(strange()),
    })?;
    ordered(all).ok_or_else(strange)
}

/// The statements that make the tables and indexes of `src`, table by table, each after those that it refers to.
pub fn schemas<S: Source>(src: &mut S) -> Result<Vec<Vec<u8>>, String> {
    match tables(src) {
        Ok(ts) => Ok(ts.into_iter().flat_map(|t| t.sql).collect()),
        Err(Replay::No(e)) => Err(e),
        Err(_) => Err(STRANGE.into()),
    }
}

enum Replay {
    /// The model's file is too short.
    Full,
    /// Its log is. The file may have made a row and its indexes in several transactions.
    Log,
    No(String),
}

/// `whole`: all in one statement, however much that is.
fn insert<D: Disk>(to: &mut Sql<D>, c: usize, table: &[u8], rows: &[Vec<Value>], whole: bool) -> Result<(), Replay> {
    if rows.is_empty() {
        return Ok(());
    }
    let mut s = b"INSERT INTO ".to_vec();
    quoted(table, &mut s);
    s.extend(b" VALUES ");
    let mut n = 0;
    for (i, r) in rows.iter().enumerate() {
        s.extend(if i > 0 { &b", ("[..] } else { b"(" });
        for j in 0..r.len() {
            n += 1;
            s.extend(format!("{}${n}", if j > 0 { ", " } else { "" }).bytes());
        }
        s.push(b')');
    }
    let params = rows.iter().flatten().map(copy).collect();
    match to.run(c, &s, &params) {
        Ok(_) => Ok(()),
        Err(Fail::Store(DbError::Full)) => Err(Replay::Full),
        // more than one transaction's log
        Err(Fail::Store(DbError::TooBig)) if rows.len() > 1 && !whole => {
            let (a, b) = rows.split_at(rows.len() / 2);
            insert(to, c, table, a, false)?;
            insert(to, c, table, b, false)
        }
        Err(Fail::Store(DbError::TooBig)) => Err(Replay::Log),
        Err(_) => Err(strange()),
    }
}

fn copy(v: &Value) -> Value {
    match v {
        Val::Null => Val::Null,
        Val::Bool(b) => Val::Bool(*b),
        Val::Int(i) => Val::Int(*i),
        Val::Text(t) => Val::Text(t.clone()),
    }
}

/// Puts `rows` into `to`, whose foreign keys to their own table have the columns `t.own`: each after those that it names, and in one statement those that name each
/// other in a circle, with all that name them.
fn insert_own<D: Disk>(to: &mut Sql<D>, c: usize, t: &Table, rows: Vec<Vec<Value>>) -> Result<(), Replay> {
    let key = |r: &[Value], cs: &[usize]| cs.iter().map(|i| r.get(*i).map(literal)).collect::<Option<Vec<_>>>().ok_or_else(strange);
    let mut at = HashMap::new();
    for (i, r) in rows.iter().enumerate() {
        at.insert(key(r, &t.pk)?, i);
    }
    // for each row those that name it, and how many it names that are not in yet
    let (mut kids, mut waits) = (vec![Vec::new(); rows.len()], vec![0; rows.len()]);
    for (i, r) in rows.iter().enumerate() {
        for cs in &t.own {
            // a key with NULL is nobody's
            if let Some(&p) = at.get(&key(r, cs)?).filter(|p| **p != i) {
                kids[p].push(i);
                waits[i] += 1;
            }
        }
    }
    let mut order: Vec<usize> = (0..rows.len()).filter(|i| waits[*i] == 0).collect();
    let mut done = 0;
    while let Some(&p) = order.get(done) {
        done += 1;
        for &i in &kids[p] {
            waits[i] -= 1;
            if waits[i] == 0 {
                order.push(i);
            }
        }
    }
    let mut rows: Vec<Option<Vec<Value>>> = rows.into_iter().map(Some).collect();
    let first: Vec<_> = order.iter().filter_map(|i| rows[*i].take()).collect();
    for some in first.chunks(some_rows(&first)) {
        insert(to, c, &t.name, some, false)?;
    }
    insert(to, c, &t.name, &rows.into_iter().flatten().collect::<Vec<_>>(), true)
}

/// How many of these rows go into one statement.
fn some_rows(rows: &[Vec<Value>]) -> usize {
    (1000 / rows.first().map_or(1, |r| r.len().max(1))).max(1)
}

/// Makes the tables of `src` in `to`, which has none.
fn replay<S: Source, D: Disk>(src: &mut S, to: &mut Sql<D>) -> Result<(), Replay> {
    let c = to.connect();
    let ts = tables(src)?;
    for t in &ts {
        for s in &t.sql {
            match to.run(c, s, &vec![]) {
                Ok(_) => {}
                Err(Fail::Store(DbError::Full)) => return Err(Replay::Full),
                Err(_) => return Err(strange()),
            }
        }
    }
    for t in &ts {
        let from = rows_at(&t.name);
        let (mut rows, mut bytes) = (Vec::new(), 0);
        each(src, from.clone(), |k, v| {
            if !k.starts_with(&from) {
                return Ok(false);
            }
            // rows that name each other are not known before all are there
            if t.own.is_empty() && (bytes > 1 << 16 || rows.len() >= some_rows(&rows)) {
                insert(to, c, &t.name, &std::mem::take(&mut rows), false)?;
                bytes = 0;
            }
            bytes += v.len();
            rows.push(values(v).ok_or_else(strange)?);
            Ok(true)
        })?;
        if t.own.is_empty() {
            insert(to, c, &t.name, &rows, false)?;
        } else {
            insert_own(to, c, t, rows)?;
        }
    }
    Ok(())
}

/// Opens a file that anybody made, if it is whole and holds tables and nothing else, exactly as this database would have stored them. It reads all pages, and needs
/// room for a second file beside it while it runs. Afterwards `files::open` will do, as long as only this program changes the file
/// and it was made for tables: what block 0 says stays, so one made for keys and values is adopted each time, or copied (`.backup`), which makes one for tables.
pub fn adopt(path: &Path) -> Result<(FileSql, Tallies), String> {
    let log = log_like(path)?;
    let (dev, t) = device(path)?;
    // a hole in the file holds nothing: the model is to take no more room than the file does, unless it must
    let there = std::fs::metadata(path).map_err(|e| at(path, e))?.blocks() / 8;
    let mut size = Size { log, pages: dev.blocks().min(there).saturating_sub(parts(log)).max(256) };
    let mut db = Database::open(dev).map_err(|e| at(path, format!("cannot be opened: {:?}", e.why)))?;
    loop {
        // it never gets a name of its own, and is gone when `draft` is
        let old = std::fs::metadata(path).map_err(|e| at(path, e))?;
        let (draft, disk) = Draft::like(path, size, &old, false).map_err(|e| opened(path, e))?;
        let mut model = Sql::create(disk, size.log).map_err(|e| at(path, format!("no model: {e:?}")))?;
        match replay(&mut db, &mut model) {
            Ok(()) => {}
            Err(Replay::Full) if size.pages < MOST / 2 => {
                size.pages += size.pages / 2;
                continue;
            }
            Err(Replay::Log) if size.log < MAX_LOG => {
                size.log = (size.log * 4).min(MAX_LOG);
                continue;
            }
            Err(Replay::Full | Replay::Log) => return Err(at(path, "no room for a model")),
            Err(Replay::No(e)) => return Err(at(path, e)),
        }
        return match Sql::adopt(db, model) {
            Ok(s) => Ok((s, t)),
            Err(Strange::Differs) => Err(at(path, STRANGE)),
            Err(Strange::Store(e)) => Err(at(path, format!("cannot be compared: {e:?}"))),
        };
    }
}
