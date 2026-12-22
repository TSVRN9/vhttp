//! `db-bench DIR [ROWS]`: this database against SQLite at `synchronous=FULL`, on files in DIR; prints the tables of docs/db/bench.md.
//! Every operation is counted (reads, writes, flushes, bytes) as well as timed: times are this machine's, counts are the code's.
use db_cli::count::Io;
use db_cli::files::{self, FileSql, Size, Tallies};
use db_cli::shell::Shell;
use db_cli::sqlite::{self, Got, Sqlite};
use db_query::exec::Out;
use dbkv::api::Database;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

type Dev = files::Dev;

/// Something that runs SQL and says how many rows it touched.
trait Engine {
    fn sql(&mut self, s: &str) -> u64;
    /// Calls on the log and on the pages so far.
    fn io(&self) -> (Io, Io);
}

struct Ours(Shell<Dev, Dev>, Tallies);

impl Ours {
    fn over((db, t): (FileSql, Tallies)) -> Ours {
        Ours(Shell::new(db), t)
    }
}

impl Engine for Ours {
    fn sql(&mut self, s: &str) -> u64 {
        match self.0.run(s.as_bytes()) {
            Ok(Out::Done) => 0,
            Ok(Out::Count(n)) => n,
            Ok(Out::Rows(_, r)) => r.len() as u64,
            Err(e) => panic!("{}: {s}", db_cli::shell::why(&e)),
        }
    }

    fn io(&self) -> (Io, Io) {
        (self.1.log.get(), self.1.pages.get())
    }
}

impl Engine for Sqlite {
    fn sql(&mut self, s: &str) -> u64 {
        match self.run(s) {
            Ok(Got::Count(n)) => n,
            Ok(Got::Rows(r)) => r.len() as u64,
            Err(e) => panic!("{e:?}: {s}"),
        }
    }

    fn io(&self) -> (Io, Io) {
        sqlite::io()
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// What one kind of operation cost, each.
struct Cost {
    n: u64,
    us: f64,
    log: Io,
    pages: Io,
}

const SLICE: Duration = Duration::from_millis(400);

/// Runs `op(i)` until the slice is over or `max` were run.
fn time<E>(e: &mut E, io: impl Fn(&E) -> (Io, Io), max: u64, mut op: impl FnMut(&mut E, u64)) -> Cost {
    let (l, p) = io(e);
    let start = Instant::now();
    let mut n = 0;
    while n < max && (n == 0 || start.elapsed() < SLICE) {
        op(e, n);
        n += 1;
    }
    let us = start.elapsed().as_secs_f64() * 1e6 / n as f64;
    let (l1, p1) = io(e);
    Cost { n, us, log: l1.since(l), pages: p1.since(p) }
}

impl Cost {
    fn row(&self, what: &str, who: &str) {
        let each = |x: u64| {
            let v = x as f64 / self.n as f64;
            if v == 0.0 { "0".into() } else if v < 10.0 { format!("{v:.2}") } else { format!("{v:.0}") }
        };
        let (l, p) = (self.log, self.pages);
        let dev = (l.ns() + p.ns()) as f64 / 1e3 / self.n as f64;
        println!(
            "| {what} | {who} | {} | {:.0} | {:.0} | {} | {} | {} | {} | {} |",
            self.n,
            self.us,
            dev,
            each(l.reads + p.reads),
            each(l.writes),
            each(p.writes),
            each((l.write_bytes + p.write_bytes) / 1024),
            each(l.flushes + p.flushes),
        );
    }
}

const HEAD: &str = "| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|";

const PAD: &str = "abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuv";

/// `n` rows, 1000 in a transaction: id in order, `k` spread by a permutation, 100 bytes of text.
fn load(e: &mut dyn Engine, table: &str, n: u64) {
    for from in (0..n).step_by(1000) {
        e.sql("BEGIN");
        for ids in (from..n.min(from + 1000)).collect::<Vec<_>>().chunks(50) {
            let rows: Vec<String> = ids.iter().map(|i| format!("({i}, {}, '{PAD}')", i * 7919 % n)).collect();
            e.sql(&format!("INSERT INTO {table} VALUES {}", rows.join(", ")));
        }
        e.sql("COMMIT");
    }
}

fn engines(dir: &Path, n: &str, size: Size) -> Vec<(&'static str, Box<dyn Engine>)> {
    let lite = |mode: &str| {
        let mut s = Sqlite::open(dir.join(format!("{n}-{mode}")).to_str().unwrap());
        s.sql(&format!("PRAGMA journal_mode={mode}"));
        s.sql("PRAGMA synchronous=FULL");
        s
    };
    vec![
        ("ours", Box::new(Ours::over(files::create(&dir.join(format!("{n}-ours")), size).unwrap()))),
        ("SQLite, WAL", Box::new(lite("WAL"))),
        ("SQLite, rollback journal", Box::new(lite("DELETE"))),
    ]
}

/// One operation of each kind on a table of `n` rows.
fn statements(dir: &Path, n: u64) {
    println!("\n### SQL, {n} rows of 100 bytes with one index\n\n{HEAD}");
    let mut costs: Vec<(&str, Vec<(&str, Cost)>)> = Vec::new();
    for (who, mut e) in engines(dir, &format!("sql{n}"), Size::default()) {
        e.sql("CREATE TABLE t (id INTEGER PRIMARY KEY, k INT NOT NULL, v TEXT NOT NULL)");
        e.sql("CREATE INDEX tk ON t (k)");
        let mut rng = Rng(42);
        let mut at = 0;
        let mut go = |what: &'static str, max: u64, op: &mut dyn FnMut(&mut dyn Engine, u64)| {
            let c = time(&mut e, |e| e.io(), max, |e, i| op(e.as_mut(), i));
            if costs.len() == at {
                costs.push((what, Vec::new()));
            }
            costs[at].1.push((who, c));
            at += 1;
        };
        go("load all, 1000 rows a transaction", 1, &mut |e, _| load(e, "t", n));
        go("SELECT by primary key", 20000, &mut |e, _| assert_eq!(e.sql(&format!("SELECT v FROM t WHERE id = {}", rng.below(n))), 1));
        go("SELECT by index", 20000, &mut |e, _| assert_eq!(e.sql(&format!("SELECT v FROM t WHERE k = {}", rng.below(n))), 1));
        go("SELECT 100 rows by key range", 5000, &mut |e, _| {
            let a = rng.below(n - 100);
            assert_eq!(e.sql(&format!("SELECT id, v FROM t WHERE id >= {a} AND id < {}", a + 100)), 100)
        });
        go("SELECT COUNT(*), SUM(k), whole table", 20, &mut |e, _| assert_eq!(e.sql("SELECT COUNT(*), SUM(k) FROM t"), 1));
        go("join, 100 rows by key", 1000, &mut |e, _| {
            let a = rng.below(n - 100);
            let q = format!("SELECT x.id, y.v FROM t x JOIN t y ON y.id = x.k WHERE x.id >= {a} AND x.id < {}", a + 100);
            assert_eq!(e.sql(&q), 100)
        });
        go("INSERT, own transaction", 5000, &mut |e, i| {
            e.sql(&format!("INSERT INTO t VALUES ({}, {}, '{PAD}')", n + i, rng.below(n)));
        });
        // a text not there before: SQLite writes nothing for a row that stays the same
        go("UPDATE by key, own transaction", 5000, &mut |e, i| {
            assert_eq!(e.sql(&format!("UPDATE t SET v = '{i}{}' WHERE id = {}", &PAD[..90], rng.below(n))), 1)
        });
        go("DELETE by key, own transaction", 1000, &mut |e, i| assert_eq!(e.sql(&format!("DELETE FROM t WHERE id = {i}")), 1));
        go("100 UPDATEs, one transaction", 200, &mut |e, i| {
            e.sql("BEGIN");
            for _ in 0..100 {
                e.sql(&format!("UPDATE t SET v = '{i}{}' WHERE id = {}", &PAD[..80], 1000 + rng.below(n - 1000)));
            }
            e.sql("COMMIT");
        });
    }
    for (what, by) in &costs {
        by.iter().for_each(|(who, c)| c.row(what, who));
    }
}

/// The key-value interface, and SQLite's nearest: a table without row ids and prepared statements.
fn keys(dir: &Path, n: u64) {
    println!("\n### Keys and values, {n} entries of 16 + 100 bytes\n\n{HEAD}");
    let key = |i: u64| format!("{:016}", i * 7919 % n).into_bytes();
    let val = |i: u64| format!("{i:09}{}", &PAD[..90]).into_bytes();
    let mut rng = Rng(7);
    let size = Size::default();
    let (l, p) = (dir.join("kv-log"), dir.join("kv"));
    let mk = |p: &Path, n| db_cli::count::Counted::new(db_disk_file::FileDisk::create(p, n).unwrap());
    let ((l, lt), (p, pt)) = (mk(&l, size.log), mk(&p, size.pages));
    let mut db = Database::create(l, p).unwrap();
    let io = |_: &Database<_, _>| (lt.get(), pt.get());
    for ids in (0..n).collect::<Vec<_>>().chunks(1000) {
        let t = db.begin().unwrap();
        ids.iter().for_each(|&i| db.put(t, &key(i), PAD.as_bytes()).unwrap());
        db.commit(t).unwrap();
    }
    let s = Sqlite::open(dir.join("kv-lite").to_str().unwrap());
    for q in ["PRAGMA journal_mode=WAL", "PRAGMA synchronous=FULL", "CREATE TABLE t (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID", "BEGIN"] {
        s.run(q).unwrap();
    }
    let mut put = s.prepare("INSERT OR REPLACE INTO t VALUES (?1, ?2)").unwrap();
    (0..n).for_each(|i| assert_eq!(put.run(&[&key(i), PAD.as_bytes()]).unwrap(), Got::Count(1)));
    s.run("COMMIT").unwrap();
    let mut get = s.prepare("SELECT v FROM t WHERE k = ?1").unwrap();
    let mut scan = s.prepare("SELECT k, v FROM t WHERE k >= ?1 LIMIT 100").unwrap();
    let rows = |r| match r {
        Ok(Got::Rows(r)) => r.len(),
        r => panic!("{r:?}"),
    };
    let t = db.begin().unwrap();
    time(&mut db, io, 20000, |d, _| assert!(d.get(t, &key(rng.below(n))).unwrap().is_some())).row("get", "ours");
    time(&mut get, |_| sqlite::io(), 20000, |g, _| assert_eq!(rows(g.run(&[&key(rng.below(n))])), 1)).row("get", "SQLite, WAL");
    let hi = |a: u64| format!("{:016}", a + 100).into_bytes();
    let lo = |a: u64| format!("{a:016}").into_bytes();
    let c = time(&mut db, io, 5000, |d, _| {
        let a = rng.below(n - 100);
        assert_eq!(d.scan(t, &lo(a), Some(&hi(a))).unwrap().len(), 100)
    });
    c.row("scan 100 entries", "ours");
    let c = time(&mut db, io, 5000, |d, _| {
        let mut k = lo(rng.below(n - 100));
        for _ in 0..100 {
            k = d.seek(t, &k).unwrap().unwrap().0;
            k.push(0);
        }
    });
    c.row("100 seeks in order", "ours");
    time(&mut scan, |_| sqlite::io(), 5000, |g, _| assert_eq!(rows(g.run(&[&lo(rng.below(n - 100))])), 100)).row("scan 100 entries", "SQLite, WAL");
    db.abort(t).unwrap();
    let c = time(&mut db, io, 5000, |d, i| {
        let t = d.begin().unwrap();
        d.put(t, &key(rng.below(n)), &val(i)).unwrap();
        d.commit(t).unwrap()
    });
    c.row("put and commit", "ours");
    let c = time(&mut put, |_| sqlite::io(), 5000, |p, i| {
        p.run(&[&key(rng.below(n)), &val(i)]).unwrap();
    });
    c.row("put and commit", "SQLite, WAL");
}

/// Opening, by how full the log is and how large the file.
fn opening(dir: &Path) {
    println!("\n### Opening\n\n| engine | page file | commits in the log | ms | reads |\n|---|---|---|---|---|");
    for (mib, commits) in [(16, 0), (16, 100), (16, 240), (256, 0), (256, 240), (1024, 0)] {
        let p = dir.join(format!("open{mib}-{commits}"));
        let mut e = Ours::over(files::create(&p, Size { pages: mib * 256, ..Size::default() }).unwrap());
        e.sql("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL)");
        (0..commits).for_each(|i| assert_eq!(e.sql(&format!("INSERT INTO t VALUES ({i}, '{PAD}')")), 1));
        drop(e);
        let start = Instant::now();
        let mut e = Ours::over(files::open(&p).unwrap());
        assert_eq!(e.sql("SELECT id FROM t WHERE id = 0"), commits.min(1));
        let (l, f) = e.io();
        println!("| ours | {mib} MiB | {commits} | {:.2} | {} |", start.elapsed().as_secs_f64() * 1e3, l.reads + f.reads);
        drop(e);
        for f in [files::log_name(&p), p] {
            std::fs::remove_file(f).unwrap();
        }
    }
    for commits in [0, 240, 900] {
        let p = dir.join(format!("open-lite{commits}"));
        let mut s = Sqlite::open(p.to_str().unwrap());
        for q in ["PRAGMA journal_mode=WAL", "PRAGMA synchronous=FULL", "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL)"] {
            s.sql(q);
        }
        (0..commits).for_each(|i| assert_eq!(s.sql(&format!("INSERT INTO t VALUES ({i}, '{PAD}')")), 1));
        // closing would empty the log: open a copy, as a crash leaves it
        let q = dir.join(format!("open-lite{commits}-copy"));
        let wal = |p: &Path| PathBuf::from(format!("{}-wal", p.display()));
        std::fs::copy(&p, &q).unwrap();
        std::fs::copy(wal(&p), wal(&q)).unwrap();
        let ((l, f), start) = (sqlite::io(), Instant::now());
        let mut s = Sqlite::open(q.to_str().unwrap());
        assert_eq!(s.sql("SELECT id FROM t WHERE id = 0"), commits.min(1));
        let took = start.elapsed().as_secs_f64() * 1e3;
        let (l1, f1) = sqlite::io();
        println!("| SQLite, WAL | grows | {commits} | {took:.2} | {} |", l1.since(l).reads + f1.since(f).reads);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().expect("usage: db-bench DIR [ROWS..]"));
    let rows: Vec<u64> = args.map(|a| a.parse().expect("a number of rows")).collect();
    let dir = dir.join(format!("db-bench-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    println!("SQLite {}.", sqlite::version());
    for &n in if rows.is_empty() { &[2000, 20000][..] } else { &rows } {
        statements(&dir, n);
    }
    keys(&dir, 20000);
    opening(&dir);
    std::fs::remove_dir_all(&dir).unwrap();
}
