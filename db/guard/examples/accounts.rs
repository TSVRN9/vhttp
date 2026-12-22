//! Eight threads move money between accounts in one file, while another adds up all of it: `cargo run -p db-guard --example accounts -- FILE`.
use db_guard::file::{Growth, Session, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use dbspec::seams::DbError;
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

/// One attempt, whole or not at all.
fn try_to_pay(s: &mut Session, from: i64, to: i64, n: i64) -> Result<bool, Fail> {
    s.run(b"BEGIN", &vec![])?;
    let has = number(&s.run(b"SELECT balance FROM account WHERE id = $1", &vec![Val::Int(from)])?);
    if has < n {
        s.run(b"ROLLBACK", &vec![])?;
        return Ok(false);
    }
    s.run(b"UPDATE account SET balance = balance - $1 WHERE id = $2", &vec![Val::Int(n), Val::Int(from)])?;
    s.run(b"UPDATE account SET balance = balance + $1 WHERE id = $2", &vec![Val::Int(n), Val::Int(to)])?;
    // when this has returned `Ok`, it is on the drive
    s.run(b"COMMIT", &vec![])?;
    Ok(true)
}

fn pay(s: &mut Session, from: i64, to: i64, n: i64) -> Result<bool, Fail> {
    loop {
        match try_to_pay(s, from, to, n) {
            // somebody else changed what this one had read, or the file was made longer: nothing of it happened
            Err(Fail::Store(DbError::Conflict | DbError::Full)) => {}
            Err(Fail::RolledBack) => {
                // nothing is open any more if it was the COMMIT that said so
                let _ = s.run(b"ROLLBACK", &vec![]);
            }
            r => return r,
        }
    }
}

pub fn run(path: &Path) -> Result<(), String> {
    let why = |e: Fail| match e {
        Fail::Store(e) => format!("{e:?}"),
        Fail::Closed => "closed".into(),
        _ => "a mistake in the SQL".into(),
    };
    let db = SqlFile::open_or_create(path, Size::default(), Growth::default()).map_err(|e| format!("{e:?}"))?;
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
