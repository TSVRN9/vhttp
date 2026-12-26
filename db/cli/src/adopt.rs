//! A file from elsewhere as a SQL database: `dbkv::session::adopt`, which is proved, and around it what need not be: this reads the entries of the file as well as
//! it can and has a new database, the model, make the same tables with ordinary statements. If something is misread here, or the file holds anything but tables, the two are not the
//! same and the file is refused. Also the schema of a database as SQL, read the same way.
use crate::backup::{why, Source};
use crate::files::{at, device, log_like, opened, Draft, FileSql, Size};
use crate::count::Tallies;
use crate::shell::literal;
use db_disk::disk::Disk;
use db_query::val::{Val, Value};
use dbkv::api::Database;
use dbkv::copy::Stop;
use dbkv::session::adopt::Strange;
use dbkv::session::{Fail, Sql};
use dbpager::tree::MOST;
use dbpager::vol::{parts, MAX_LOG};
use dbspec::seams::DbError;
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

/// The statements that make the table `name`, whose schema the store has as `row` (`db_query::layout::schema_row`).
fn schema(name: &[u8], row: &[Value]) -> Option<Vec<Vec<u8>>> {
    let mut it = row.iter();
    let mut int = |it: &mut std::slice::Iter<Value>| match it.next()? {
        Val::Int(i) => Some(*i),
        _ => None,
    };
    let text = |it: &mut std::slice::Iter<'_, Value>| match it.next()? {
        Val::Text(t) => Some(t.clone()),
        _ => None,
    };
    let count = |n: i64| usize::try_from(n).ok().filter(|n| *n <= row.len());
    let mut s = b"CREATE TABLE ".to_vec();
    quoted(name, &mut s);
    s.extend(b" (");
    let mut cols = Vec::new();
    for _ in 0..count(int(&mut it)?)? {
        cols.push(text(&mut it)?);
        let (code, rest) = (int(&mut it)?, it.next()?);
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
    let mut named = |it: &mut std::slice::Iter<Value>, n: usize| -> Option<Vec<&Vec<u8>>> {
        (0..n).map(|_| cols.get(usize::try_from(int(it)?).ok()?)).collect()
    };
    let n = match it.next()? {
        Val::Int(n) => count(*n)?,
        _ => return None,
    };
    s.extend(b"PRIMARY KEY ");
    list(named(&mut it, n)?.into_iter(), &mut s);
    s.push(b')');
    let mut all = vec![s];
    while it.len() > 0 {
        let index = text(&mut it)?;
        let n = match it.next()? {
            Val::Int(n) => *n,
            _ => return None,
        };
        let mut s = if n < 0 { b"CREATE UNIQUE INDEX ".to_vec() } else { b"CREATE INDEX ".to_vec() };
        quoted(&index, &mut s);
        s.extend(b" ON ");
        quoted(name, &mut s);
        s.push(b' ');
        list(named(&mut it, count(if n < 0 { -1 - n } else { n })?)?.into_iter(), &mut s);
        all.push(s);
    }
    Some(all)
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

/// Reads `src` from `from` on, some entries at a time, until `f` says that it is enough.
fn each<S: Source>(src: &mut S, mut f: impl FnMut(&[u8], &[u8]) -> Result<bool, Replay>) -> Result<(), Replay> {
    let mut snap = src.begin().map_err(Replay::No)?;
    // the entries of indexes come before
    let mut from = vec![2];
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

/// The statements that make the tables and indexes of `src`, table by table.
pub fn schemas<S: Source>(src: &mut S) -> Result<Vec<Vec<u8>>, String> {
    let mut all = Vec::new();
    let r = each(src, |k, v| match place(k) {
        Some((t, false)) => {
            all.extend(values(v).and_then(|r| schema(&t, &r)).ok_or(Replay::No(STRANGE.into()))?);
            Ok(true)
        }
        Some(_) => Ok(false),
        None => Err(Replay::No(STRANGE.into())),
    });
    match r {
        Err(Replay::No(e)) => Err(e),
        _ => Ok(all),
    }
}

enum Replay {
    /// The model's file is too short.
    Full,
    /// Its log is. The file may have made a row and its indexes in several transactions.
    Log,
    No(String),
}

/// Rows of one table that the model does not have yet.
#[derive(Default)]
struct Batch {
    table: Vec<u8>,
    rows: Vec<Vec<Value>>,
    bytes: usize,
}

impl Batch {
    fn store<D: Disk>(&mut self, to: &mut Sql<D>, c: usize) -> Result<(), Replay> {
        let rows = std::mem::take(&mut self.rows);
        self.bytes = 0;
        insert(to, c, &self.table, &rows)
    }
}

fn insert<D: Disk>(to: &mut Sql<D>, c: usize, table: &[u8], rows: &[Vec<Value>]) -> Result<(), Replay> {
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
        Err(Fail::Store(DbError::TooBig)) if rows.len() > 1 => {
            let (a, b) = rows.split_at(rows.len() / 2);
            insert(to, c, table, a)?;
            insert(to, c, table, b)
        }
        Err(Fail::Store(DbError::TooBig)) => Err(Replay::Log),
        Err(_) => Err(Replay::No(STRANGE.into())),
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

/// Makes the tables of `src` in `to`, which has none.
fn replay<S: Source, D: Disk>(src: &mut S, to: &mut Sql<D>) -> Result<(), Replay> {
    let no = || Replay::No(STRANGE.into());
    let c = to.connect();
    let mut b = Batch::default();
    each(src, |k, v| {
        let (table, is_row) = place(k).ok_or_else(no)?;
        let row = values(v).ok_or_else(no)?;
        if !is_row {
            for s in schema(&table, &row).ok_or_else(no)? {
                match to.run(c, &s, &vec![]) {
                    Ok(_) => {}
                    Err(Fail::Store(DbError::Full)) => return Err(Replay::Full),
                    Err(_) => return Err(no()),
                }
            }
            return Ok(true);
        }
        if table != b.table || b.bytes > 1 << 16 || b.rows.len() * row.len() > 1000 {
            b.store(to, c)?;
            b.table = table;
        }
        b.bytes += v.len();
        b.rows.push(row);
        Ok(true)
    })?;
    b.store(to, c)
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
