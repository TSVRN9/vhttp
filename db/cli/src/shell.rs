//! The shell: a text goes in, statements run, answers come out. It knows nothing of files, so the stress run drives the same code on
//! devices that lose power.
use db_disk::disk::Disk;
use db_query::exec::Out;
use db_query::sem::SqlErr;
use db_query::val::{Val, Value};
use dbkv::session::{Fail, Sql};
use dbpager::refused::{Refused, FORMAT};
use dbspec::seams::{Damage, DbError, Harm, Place};
use std::io::{self, Write};

/// How rows are written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Values with `|` between them, NULL as nothing: the `sqlite3` shell's default.
    List,
    /// SQL literals with commas between them: nothing is ambiguous.
    Quote,
    /// Columns with their names, for people.
    Table,
}

/// The first statement of `s`, its semicolon included, and the rest. `None`: no semicolon ends one yet. The rules for quotes and
/// comments are the lexer's (`db_query::lex`); it alone decides what the statement is.
pub fn first(s: &[u8]) -> Option<(&[u8], &[u8])> {
    let mut i = 0;
    while i < s.len() {
        match s[i] {
            b';' => return Some(s.split_at(i + 1)),
            // a doubled quote is the end of one string and the start of the next
            q @ (b'\'' | b'"') => i += 1 + s[i + 1..].iter().position(|&c| c == q)?,
            b'-' if s.get(i + 1) == Some(&b'-') => i += s[i..].iter().position(|&c| c == b'\n')?,
            _ => (),
        }
        i += 1;
    }
    None
}

/// Nothing but spaces, comments and semicolons.
pub fn is_blank(mut s: &[u8]) -> bool {
    loop {
        match s {
            [] => return true,
            [b' ' | b'\t' | b'\r' | b'\n' | b'\x0b' | b'\x0c' | b';', r @ ..] => s = r,
            [b'-', b'-', ..] => match s.iter().position(|&c| c == b'\n') {
                Some(n) => s = &s[n..],
                None => return true,
            },
            _ => return false,
        }
    }
}

pub fn why(f: &Fail) -> String {
    match f {
        Fail::Sql(e) => sql_error(e).into(),
        Fail::Store(DbError::Conflict) => "Conflict: others have committed, and one of the answers of this transaction would now be another; it is rolled back, run it again".into(),
        Fail::Store(DbError::Io) => "Io: the device failed; .open the database again to see what was kept".into(),
        Fail::Store(DbError::TooBig) => "TooBig: a row or a key is too long, or the log too short for the transaction; it is rolled back; .compact N makes a log of N MiB".into(),
        Fail::Store(DbError::Full) => "Full: no room for more pages; the transaction is rolled back; dbsh --grow-mib makes the file longer".into(),
        Fail::Store(DbError::Read(w)) => format!("Read: {} cannot be read; the transaction is rolled back", place(w)),
        Fail::Store(DbError::Corrupt(w)) => format!("Corrupt: {} is damaged; the transaction is rolled back; .check names all that is", place(w)),
        // a SQL database never lends its device (`Sql::inv`)
        Fail::Store(DbError::Busy) => "Busy: the device is out for a flush; run it again".into(),
        Fail::RolledBack => "RolledBack: the transaction was rolled back by an earlier error; ROLLBACK ends it".into(),
        Fail::Limit => "Limit: the transaction would keep more answers for its COMMIT than the connection may; it is rolled back".into(),
        Fail::Closed => "Closed: the device failed earlier; .open the database again".into(),
        Fail::NoConn => "NoConn: no such connection".into(),
    }
}

fn sql_error(e: &SqlErr) -> &'static str {
    match e {
        SqlErr::Syntax => "Syntax: not a statement of this SQL",
        SqlErr::NoSuchTable => "NoSuchTable: no such table",
        SqlErr::TableExists => "TableExists: the table exists",
        SqlErr::IndexExists => "IndexExists: the table has an index of that name",
        SqlErr::Check => "Check: a CHECK of the table is false for the row",
        SqlErr::ForeignKey => "ForeignKey: a row would be without the row that its foreign key names",
        SqlErr::NoSuchIndex => "NoSuchIndex: the table has no such index",
        SqlErr::DuplicateTable => "DuplicateTable: two tables of FROM have one name",
        SqlErr::NoSuchColumn => "NoSuchColumn: no such column",
        SqlErr::AmbiguousColumn => "AmbiguousColumn: more than one table has the column",
        SqlErr::DuplicateColumn => "DuplicateColumn: a column is named twice",
        SqlErr::PrimaryKey => "PrimaryKey: a table needs exactly one PRIMARY KEY",
        SqlErr::TooMany => "TooMany: too many columns or tables",
        SqlErr::WrongType => "WrongType: a value of the wrong type",
        SqlErr::BadText => "BadText: CAST cannot read the text as a value of that type",
        SqlErr::WrongCount => "WrongCount: a row of VALUES of the wrong length",
        SqlErr::NoSuchParam => "NoSuchParam: the parameter has no value",
        SqlErr::OutOfRange => "OutOfRange: an integer outside 64 bits, or a negative LIMIT",
        SqlErr::DivisionByZero => "DivisionByZero: division by zero",
        SqlErr::NotNull => "NotNull: NULL in a column that is NOT NULL",
        SqlErr::Unique => "Unique: the primary key is there already",
        SqlErr::Aggregate => "Aggregate: an aggregate where none can be",
        SqlErr::NotGrouped => "NotGrouped: a column neither grouped nor in an aggregate",
        SqlErr::TxnControl => "TxnControl: no transaction is open, or one is already",
    }
}

/// A line for one damaged block.
pub fn damage(d: &Damage) -> String {
    let what = match d.kind {
        Harm::Unreadable => "cannot be read",
        Harm::Wrong => "has a wrong checksum or is an old version",
    };
    format!("{} {what}", place(&d.place))
}

/// Why a file is not opened.
pub fn refused(e: &Refused) -> String {
    match e {
        Refused::Io => "the device failed".into(),
        Refused::NotOurs => "not a database".into(),
        Refused::Format(v) => format!("a database in format {}; this program reads format {} only", v.escape_ascii(), FORMAT as char),
        Refused::Flushes(k) => format!("a database with a log of kind {k}, which this program does not know: a newer one made it"),
        Refused::Shorter { was, is } => format!("cut short: the file had at least {was} blocks of 4 KiB and has {is}"),
        Refused::Header(Harm::Unreadable) => "block 0, the header, cannot be read".into(),
        Refused::Header(Harm::Wrong) => "block 0, the header, is damaged".into(),
        Refused::Log => "the log is damaged".into(),
        Refused::Damaged(d) => damage(d),
        Refused::Broken(p) => format!("the free list or the tree is broken at page {p}, though no checksum is wrong: not written by this program"),
        Refused::TooBig => "more blocks than this machine counts".into(),
    }
}

fn place(w: &Place) -> String {
    match w {
        Place::Page(p) => format!("page {p}"),
        Place::Table(p) => format!("the table of pages {p} to {}", p + 507),
        Place::Index => "the table of the tables".into(),
        Place::Unsaid => "a page".into(),
    }
}

/// A value as an SQL literal.
pub fn literal(v: &Value) -> Vec<u8> {
    match v {
        Val::Null => b"NULL".to_vec(),
        Val::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
        Val::Int(i) => i.to_string().into(),
        Val::Text(t) => {
            let mut s = vec![b'\''];
            for &c in t {
                s.extend(std::iter::repeat_n(c, 1 + (c == b'\'') as usize));
            }
            s.push(b'\'');
            s
        }
    }
}

fn plain(v: &Value) -> Vec<u8> {
    match v {
        Val::Null => Vec::new(),
        Val::Text(t) => t.clone(),
        v => literal(v),
    }
}

/// A value that cannot move the cursor or break the table.
fn cell(v: &Value) -> String {
    match v {
        Val::Null => "NULL".into(),
        v => visible(&plain(v)),
    }
}

fn visible(s: &[u8]) -> String {
    String::from_utf8_lossy(s).chars().map(|c| if c.is_control() { c.escape_default().to_string() } else { c.into() }).collect()
}

fn joined(out: &mut impl Write, row: &[Value], f: fn(&Value) -> Vec<u8>, by: &[u8]) -> io::Result<()> {
    for (i, v) in row.iter().enumerate() {
        out.write_all(if i > 0 { by } else { b"" })?;
        out.write_all(&f(v))?;
    }
    out.write_all(b"\n")
}

fn table(out: &mut impl Write, names: &[Vec<u8>], rows: &[Vec<Value>]) -> io::Result<()> {
    let head: Vec<String> = names.iter().map(|n| visible(n)).collect();
    let body: Vec<Vec<String>> = rows.iter().map(|r| r.iter().map(cell).collect()).collect();
    let wide = |s: &String| s.chars().count();
    let width: Vec<usize> =
        (0..head.len()).map(|c| body.iter().map(|r| wide(&r[c])).chain([wide(&head[c])]).max().unwrap_or(0)).collect();
    let line = |out: &mut dyn Write, r: &[String]| {
        let cells: Vec<String> = r.iter().zip(&width).map(|(s, w)| format!("{s:<w$}")).collect();
        writeln!(out, "{}", cells.join(" | ").trim_end())
    };
    line(out, &head)?;
    writeln!(out, "{}", width.iter().map(|&w| "-".repeat(w)).collect::<Vec<_>>().join("-+-"))?;
    for r in &body {
        line(out, r)?;
    }
    let n = rows.len();
    writeln!(out, "({n} row{})", if n == 1 { "" } else { "s" })
}

/// Writes an answer. The list and quote modes write rows only, as the `sqlite3` shell does.
pub fn show(out: &mut impl Write, mode: Mode, r: &Out) -> io::Result<()> {
    match (r, mode) {
        (Out::Rows(names, rows) | Out::Returned(names, rows), Mode::Table) => table(out, names, rows),
        (Out::Rows(_, rows) | Out::Returned(_, rows), Mode::List) => rows.iter().try_for_each(|r| joined(out, r, plain, b"|")),
        (Out::Rows(_, rows) | Out::Returned(_, rows), Mode::Quote) => rows.iter().try_for_each(|r| joined(out, r, literal, b",")),
        (Out::Count(n), Mode::Table) => writeln!(out, "({n} row{} changed)", if *n == 1 { "" } else { "s" }),
        _ => Ok(()),
    }
}

/// Connections of one database, by the numbers its user gives them.
pub struct Shell<D: Disk> {
    pub db: Sql<D>,
    conns: Vec<(u64, usize)>,
    now: usize,
    /// The connection whose transaction is the snapshot of a backup, once there was one.
    spare: Option<usize>,
}

impl<D: Disk> Shell<D> {
    pub fn new(mut db: Sql<D>) -> Self {
        let now = db.connect();
        Shell { db, conns: vec![(0, now)], now, spare: None }
    }

    /// Makes connection `name` the current one; a new name is a new connection.
    pub fn switch(&mut self, name: u64) {
        self.now = match self.conns.iter().find(|c| c.0 == name) {
            Some(c) => c.1,
            None => {
                let c = self.db.connect();
                self.conns.push((name, c));
                c
            }
        };
    }

    /// The database and a connection in no transaction that no user can name.
    pub fn source(&mut self) -> (&mut Sql<D>, usize) {
        let c = *self.spare.get_or_insert_with(|| self.db.connect());
        (&mut self.db, c)
    }

    /// Runs one statement on the current connection.
    pub fn run(&mut self, sql: &[u8]) -> Result<Out, Fail> {
        self.db.run(self.now, sql, &Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statements_end_where_the_lexer_says() {
        let s = b"SELECT 'a;''b' -- c; '\n, \";\"; x";
        let (a, b) = first(s).unwrap();
        assert_eq!((a.len(), b), (s.len() - 2, &b" x"[..]));
        assert!(first(b"SELECT 'a;").is_none() && first(b"SELECT -- ;").is_none() && first(b"").is_none());
        assert!(is_blank(b" -- x\n ;\t") && !is_blank(b"- - x"));
    }

    #[test]
    fn answers_as_text() {
        let rows = vec![vec![Val::Int(-1), Val::Null, Val::Text(b"it's\n".to_vec())], vec![Val::Bool(true), Val::Null, Val::Text(vec![])]];
        let r = Out::Rows(vec![b"a".to_vec(), b"bc".to_vec(), b"d".to_vec()], rows);
        let text = |m| {
            let mut v = Vec::new();
            show(&mut v, m, &r).unwrap();
            String::from_utf8(v).unwrap()
        };
        assert_eq!(text(Mode::List), "-1||it's\n\nTRUE||\n");
        assert_eq!(text(Mode::Quote), "-1,NULL,'it''s\n'\nTRUE,NULL,''\n");
        assert_eq!(text(Mode::Table), "a    | bc   | d\n-----+------+-------\n-1   | NULL | it's\\n\nTRUE | NULL |\n(2 rows)\n");
    }
}
