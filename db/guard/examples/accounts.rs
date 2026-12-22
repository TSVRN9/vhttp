//! Eight threads move money between accounts in one file, while another adds up all of it: `cargo run -p db-guard --example accounts -- FILE`.
use db_guard::file::{Growth, Session, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use std::path::Path;
use std::thread;

fn number(o: &Out) -> i64 {
    match o {
        Out::Rows(_, rows) => match rows.first().map(|r| &r[0]) {
            Some(Val::Int(n)) => *n,
            _ => 0,
        },
        _ => 0,
    }
}

/// Whole or not at all, and on the drive when it returns `Ok`. If somebody else changes what it has read, it runs again.
fn pay(s: &mut Session, from: i64, to: i64, n: i64) -> Result<bool, Fail> {
    s.transact(|t| {
        let has = number(&t.run(b"SELECT balance FROM account WHERE id = $1", &vec![Val::Int(from)])?);
        if has < n {
            return Ok(false);
        }
        t.run(b"UPDATE account SET balance = balance - $1 WHERE id = $2", &vec![Val::Int(n), Val::Int(from)])?;
        t.run(b"UPDATE account SET balance = balance + $1 WHERE id = $2", &vec![Val::Int(n), Val::Int(to)])?;
        Ok(true)
    })
}

pub fn run(path: &Path) -> Result<(), String> {
    let why = |e: Fail| e.to_string();
    let db = SqlFile::open_or_create(path, Size::default(), Growth::default()).map_err(|e| e.to_string())?;
    let mut s = db.session().map_err(why)?;
    s.run(b"CREATE TABLE account (id INT PRIMARY KEY, balance INT NOT NULL)", &vec![]).map_err(why)?;
    for id in 0..10 {
        s.run(b"INSERT INTO account VALUES ($1, 100)", &vec![Val::Int(id)]).map_err(why)?;
    }
    thread::scope(|t| {
        let all: Vec<_> = (0..8i64).map(|w| {
            let db = &db;
            t.spawn(move || {
                let mut s = db.session()?;
                for i in 0..50 {
                    pay(&mut s, (w + i) % 10, (w * 3 + i * 7 + 1) % 10, 5)?;
                }
                Ok(())
            })
        }).collect();
        // a snapshot each time: it waits for no writer, and no money is ever missing in one
        while all.iter().any(|h| !h.is_finished()) {
            let r = db.reader().map_err(why)?;
            if let Ok(o) = r.query(b"SELECT SUM(balance) FROM account", &vec![]) {
                assert_eq!(number(&o), 1000);
            }
        }
        for h in all {
            h.join().map_err(|_| "a thread panicked")?.map_err(why)?;
        }
        Ok(())
    })
}

#[allow(dead_code)]
fn main() -> Result<(), String> {
    let path = std::env::args_os().nth(1).ok_or("usage: accounts FILE")?;
    run(Path::new(&path))
}
