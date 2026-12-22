//! `transact`: run again when it must be, and only then.
use db_guard::file::{Growth, Session, Size, SqlFile};
use db_guard::transact::Tx;
use db_query::exec::Out;
use db_query::sem::SqlErr;
use db_query::val::Val;
use dbkv::session::Fail;
use dbspec::seams::DbError;
use std::fmt;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("transact-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A program's own error.
#[derive(Debug)]
enum Mine {
    Poor,
    Db(Fail),
}
impl From<Fail> for Mine {
    fn from(e: Fail) -> Self {
        Mine::Db(e)
    }
}
impl fmt::Display for Mine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for Mine {}

const SMALL: Size = Size { log: 64, pages: 60 };

fn int(o: Out) -> i64 {
    match o {
        Out::Rows(_, r) => match r[0][0] {
            Val::Int(n) => n,
            _ => panic!(),
        },
        _ => panic!(),
    }
}
fn get(t: &mut Tx, id: i64) -> Result<i64, Fail> {
    t.run(b"SELECT v FROM t WHERE id = $1", &vec![Val::Int(id)]).map(int)
}
fn set(t: &mut Tx, id: i64, v: i64) -> Result<(), Fail> {
    t.run(b"UPDATE t SET v = $2 WHERE id = $1", &vec![Val::Int(id), Val::Int(v)]).map(drop)
}
fn sum(s: &mut Session) -> i64 {
    int(s.run(b"SELECT SUM(v) FROM t", &vec![]).unwrap())
}
/// Ten accounts with 100 each.
fn made(d: &Dir, g: Growth) -> (SqlFile, Session) {
    let f = SqlFile::create(&d.0.join("a.db"), SMALL, g).unwrap();
    let mut s = f.session().unwrap();
    s.run(b"CREATE TABLE t (id INT PRIMARY KEY, v INT)", &vec![]).unwrap();
    s.run(b"CREATE TABLE big (id INT PRIMARY KEY, x TEXT)", &vec![]).unwrap();
    for i in 0..10 {
        s.run(b"INSERT INTO t VALUES ($1, 100)", &vec![Val::Int(i)]).unwrap();
    }
    (f, s)
}

/// Threads move money, others compact the file and make it grow: each transfer happens once.
#[test]
fn transfers() {
    let d = Dir::new("transfers");
    let (f, mut s) = made(&d, Growth { step: 40, most: u64::MAX });
    let again = AtomicU32::new(0);
    std::thread::scope(|sc| {
        for w in 0..6i64 {
            let (f, again) = (&f, &again);
            sc.spawn(move || {
                let mut s = f.session().unwrap();
                for i in 0..60 {
                    let (a, b) = ((w + i) % 10, (w * 3 + i * 7 + 1) % 10);
                    let r = s.transact(|t| {
                        again.fetch_add(t.tries().min(2) - 1, SeqCst);
                        let has = get(t, a)?;
                        if has < 5 {
                            return Err(Mine::Poor);
                        }
                        set(t, a, has - 5)?;
                        let to = get(t, b)?;
                        set(t, b, to + 5)?;
                        t.run(b"INSERT INTO big VALUES ($1, $2)", &vec![Val::Int(w * 1000 + i), Val::Text(vec![b'x'; 2000])])?;
                        Ok(())
                    });
                    assert!(matches!(r, Ok(()) | Err(Mine::Poor)), "{r:?}");
                    assert!(s.is_idle());
                }
            });
        }
        for _ in 0..10 {
            std::thread::sleep(std::time::Duration::from_millis(30));
            f.compact_with(64).unwrap();
        }
    });
    assert!(again.load(SeqCst) > 0);
    assert_eq!(sum(&mut s), 1000);
}

#[test]
fn errors_and_panics_roll_back() {
    let d = Dir::new("errors");
    let (_f, mut s) = made(&d, Growth::default());
    // an error of one's own
    let r: Result<(), Mine> = s.transact(|t| {
        set(t, 1, 0)?;
        Err(Mine::Poor)
    });
    assert!(matches!(r, Err(Mine::Poor)) && s.is_idle() && sum(&mut s) == 1000);
    // one of SQL, passed on, and one met
    let r = s.transact(|t| {
        set(t, 1, 0)?;
        t.run(b"SELECT nothing FROM t", &vec![])
    });
    assert!(matches!(r, Err(Fail::Sql(SqlErr::NoSuchColumn))) && sum(&mut s) == 1000);
    s.transact(|t| {
        set(t, 1, 101)?;
        assert!(t.run(b"INSERT INTO t VALUES (1, 1)", &vec![]).is_err());
        Ok::<_, Fail>(())
    })
    .unwrap();
    assert_eq!(sum(&mut s), 1001);
    // a panic
    let r = catch_unwind(AssertUnwindSafe(|| s.transact(|t| -> Result<(), Fail> { set(t, 1, 0).and_then(|()| panic!("mine")) })));
    assert!(r.is_err() && s.is_idle() && sum(&mut s) == 1001);
}

#[test]
fn begin_and_commit_are_not_for_the_function() {
    let d = Dir::new("control");
    let (_f, mut s) = made(&d, Growth::default());
    for q in [&b"COMMIT"[..], b"ROLLBACK", b"BEGIN", b" commit ;"] {
        s.transact(|t| {
            set(t, 1, 7)?;
            assert!(matches!(t.run(q, &vec![]), Err(Fail::Sql(SqlErr::TxnControl))));
            set(t, 1, 100)
        })
        .unwrap();
    }
    assert_eq!(sum(&mut s), 1000);
    // one that is open stays, and is not mixed with this
    s.run(b"BEGIN", &vec![]).unwrap();
    s.run(b"UPDATE t SET v = 0 WHERE id = 1", &vec![]).unwrap();
    assert!(matches!(s.transact(|t| set(t, 2, 0)), Err(Fail::Sql(SqlErr::TxnControl))));
    s.run(b"COMMIT", &vec![]).unwrap();
    assert_eq!(sum(&mut s), 900);
}

/// `Full` and `TooBig` end it when nothing can be better next time, also if the function hides them.
#[test]
fn no_try_without_hope() {
    let d = Dir::new("hope");
    let (_f, mut s) = made(&d, Growth { step: 40, most: 400 });
    let (mut n, mut id) = (0, 0);
    let mut add = |s: &mut Session, len: usize, hide: bool| {
        s.transact(|t| {
            n += 1;
            id += 1;
            let r = t.run(b"INSERT INTO big VALUES ($1, $2)", &vec![Val::Int(id), Val::Text(vec![b'x'; len])]);
            if hide { Ok(()) } else { r.map(drop) }
        })
        .map(|()| n)
        .map_err(|e| (e, n))
    };
    let r = add(&mut s, 400_000, true);
    assert!(matches!(r, Err((Fail::Store(DbError::TooBig), _))), "{r:?}");
    let e = loop {
        if let Err((e, _)) = add(&mut s, 20_000, false) {
            break e;
        }
    };
    assert!(matches!(e, Fail::Store(DbError::Full)), "{e:?}");
    assert!(s.is_idle() && sum(&mut s) == 1000);
}

/// Of keys and values: many add to one number.
#[test]
fn pairs() {
    let dev = db_disk_file::FileDisk::create;
    let d = Dir::new("pairs");
    let p = d.0.join("k");
    let db = db_guard::Db::new(dbkv::api::Database::create(dev(&p, 2000).unwrap(), 64).ok().unwrap()).unwrap();
    std::thread::scope(|sc| {
        for _ in 0..6 {
            sc.spawn(|| {
                for _ in 0..50 {
                    db.transact(|t| {
                        let n = t.get(b"n")?.map_or(0, |v| u64::from_be_bytes(v.try_into().unwrap()));
                        t.put(b"n", &(n + 1).to_be_bytes())
                    })
                    .unwrap();
                }
            });
        }
    });
    let n = db.transact(|t| t.get(b"n")).unwrap().unwrap();
    assert_eq!(n, 300u64.to_be_bytes());
}
