//! `db_cli::adopt`: which files it takes, on real files.
use db_cli::adopt::{adopt, schemas};
use db_cli::backup::{backup, compact};
use db_cli::files::{self, Size};
use db_cli::random::{Gen, Profile};
use db_cli::sim::Rng;
use db_disk_file::FileDisk;
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::api::Database;
use dbpager::duo::{made_for, Content};
use db_cli::shell::{literal, why};
use db_query::val::Value;
use std::path::PathBuf;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("db-adopt-{}-{name}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }

    fn at(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run(db: &mut files::FileSql, c: usize, sql: &[u8], params: Vec<Value>) -> Out {
    db.run(c, sql, &params).unwrap_or_else(|e| panic!("{}: {}", String::from_utf8_lossy(sql), why(&e)))
}

const SIZE: Size = Size { log: 60, pages: 600 };

const OTHER: &str = "SELECT * FROM \"a \"\"b\"\"\"";

const TABLES: &[&str] = &[
    "CREATE TABLE \"a \"\"b\"\"\" (\"select\" INT DEFAULT -9223372036854775808, \"é ;\" TEXT DEFAULT 'it''s' NOT NULL, c BOOL NOT NULL, d BOOL DEFAULT FALSE, PRIMARY KEY (c, \"select\"))",
    "CREATE TABLE t (x TEXT PRIMARY KEY, y INT UNIQUE, z TEXT, UNIQUE (z, y))",
    "INSERT INTO t VALUES ('', NULL, NULL), ('b', -1, 'z'), ('c', 9223372036854775807, NULL)",
    "ALTER TABLE t ADD COLUMN w TEXT NOT NULL DEFAULT 'new'",
    "CREATE INDEX i ON t (w, z)",
    "DROP INDEX unique_1 ON t",
    "CREATE UNIQUE INDEX j ON t (z, x)",
    "CREATE TABLE empty (k INT PRIMARY KEY)",
];

/// Tables that name each other, made in another order than that of their names, with each form that an expression has.
const TIED: &[&str] = &[
    "CREATE TABLE z (a INT, b TEXT, PRIMARY KEY (b, a), CHECK (a BETWEEN 1 AND 50 OR a IN (100, 200, - 5) OR a IS NULL))",
    "CREATE TABLE m (id INT PRIMARY KEY, \"up \"\"x\" INT REFERENCES m ON DELETE CASCADE, b TEXT, a INT, FOREIGN KEY (a, b) REFERENCES z (a, b) ON DELETE CASCADE)",
    "CREATE TABLE gone (k INT PRIMARY KEY REFERENCES m, CHECK (k > 0))",
    "CREATE TABLE \"a\" (k INT PRIMARY KEY CHECK (- - k = k AND -(-9223372036854775808 + 1) > k), m INT NOT NULL REFERENCES m, t TEXT DEFAULT 'it''s', f BOOL, \
     CHECK (NOT (k = 1 AND f) AND (NOT f OR k <> 2) AND (k + 1) * 2 - (3 - 1) >= k - 1 - 1 AND 7 / (1 + 1) % 2 < 100), \
     CHECK (CASE WHEN f THEN k WHEN t LIKE 'x%' THEN 2 ELSE CASE k WHEN 7 THEN NULL ELSE 3 END END <= 1000), \
     CHECK (COALESCE(t, UPPER(LOWER(t)), 'a' || ('b' || 'c')) <> TRIM(LTRIM(RTRIM(' '))) || CAST(CAST('1' AS INT) AS TEXT)), \
     CHECK (CAST('true' AS BOOL) AND LENGTH(SUBSTR(REPLACE(t, 'a', 'b'), 1)) + ABS(k) > NULLIF(k, k)), \
     CHECK ((k > 0) = (k >= 1) AND (f IS NULL) IS NOT NULL AND t NOT LIKE 'no%'), FOREIGN KEY (k) REFERENCES \"a\")",
    "DROP TABLE gone",
    "CREATE TABLE b (k INT PRIMARY KEY REFERENCES m, x INT REFERENCES \"a\")",
    "ALTER TABLE \"a\" ADD COLUMN n INT DEFAULT 4",
    "INSERT INTO z VALUES (1, 'o'), (200, 'o'), (-5, 'p')",
    // a chain against the order of the keys, and a circle with a tail
    "INSERT INTO m VALUES (1, 2, 'o', 1), (2, 3, NULL, 7), (3, NULL, 'p', -5), (4, 5, 'o', 200), (5, 4, NULL, NULL), (0, 4, 'o', 1), (9, 9, NULL, NULL)",
    "INSERT INTO \"a\" (k, m, t) VALUES (3, 1, 'x1'), (7, 9, 'y')",
    "INSERT INTO b VALUES (9, 7), (4, 3), (0, NULL)",
];

/// All that a table can have. A part more, in the schema or in an expression, and this does not compile until `TIED` or `TABLES` has it.
#[allow(dead_code)]
fn all_is_there(s: db_query::schema::Schema, e: db_query::schema::CExpr) {
    use db_query::sem::{Fun::*, Fun3::*, RExpr::*};
    let db_query::schema::Schema { cols: _, pk: _, idx: _, checks: _, links: _, kids: _ } = s;
    match e {
        Lit(_) | Col(_) | Not(_) | Neg(_) | IsNull(_) | Bin(..) | If(..) | Coalesce(..) | Among(..) => {}
        Fun(Abs | Length | Lower | Upper | Trim | Ltrim | Rtrim | ToText | ToInt | ToBool, _) => {}
        Fun3(Substr | Replace | NullIf, ..) => {}
    }
}

#[test]
fn takes_checks_and_foreign_keys() {
    let d = Dir::new("tied");
    let (mut db, _) = files::create(&d.at("d"), SIZE).unwrap();
    let c = db.connect();
    for s in TIED {
        run(&mut db, c, s.as_bytes(), vec![]);
    }
    // longer than one statement of the replay
    for i in 10..3000 {
        run(&mut db, c, b"INSERT INTO m VALUES ($1, $2, NULL, NULL)", vec![Val::Int(-i), Val::Int(if i % 100 == 10 { 9 } else { 1 - i })]);
    }
    let text = schemas(&mut (&mut db, c)).unwrap();
    let was: Vec<String> = ["z", "m", "\"a\"", "b"].iter().map(|t| rows(&mut db, &format!("SELECT * FROM {t}"))).collect();
    drop(db);
    let (mut db, _) = adopt(&d.at("d")).unwrap();
    let is: Vec<String> = ["z", "m", "\"a\"", "b"].iter().map(|t| rows(&mut db, &format!("SELECT * FROM {t}"))).collect();
    assert_eq!(is, was);
    let (mut again, _) = files::create(&d.at("e"), SIZE).unwrap();
    let c = again.connect();
    for s in &text {
        run(&mut again, c, s, vec![]);
    }
    assert_eq!(schemas(&mut (&mut again, c)).unwrap(), text);
    // a row without the one that it names is no table of ours
    drop(db);
    let mut db = Database::open(FileDisk::open(&d.at("d")).unwrap()).ok().unwrap();
    let t = db.begin().unwrap();
    let k = db.scan(t, b"", None).unwrap().into_iter().map(|e| e.0).rfind(|k| k.starts_with(b"\x02\x01\x04a\0\x01")).unwrap();
    db.delete(t, &k).unwrap();
    db.commit(t).unwrap();
    drop(db);
    assert!(adopt(&d.at("d")).is_err());
}

fn made(path: &std::path::Path) {
    let (mut db, _) = files::create(path, SIZE).unwrap();
    let c = db.connect();
    for s in TABLES {
        run(&mut db, c, s.as_bytes(), vec![]);
    }
    for i in 0..300 {
        // zeros in texts, and some that are too long for a key
        let long = vec![(i % 3) as u8; if i % 50 == 0 { 9000 } else { i % 40 }];
        run(&mut db, c, b"INSERT INTO t VALUES ($1, $2, $3, $4)", vec![
            Val::Text(format!("k{i}").into()),
            if i % 7 == 0 { Val::Null } else { Val::Int(i as i64 * 977) },
            Val::Text(long.clone()),
            Val::Text(long),
        ]);
    }
    run(&mut db, c, b"INSERT INTO \"a \"\"b\"\"\" (c) VALUES (TRUE), (FALSE)", vec![]);
}

fn rows(db: &mut files::FileSql, sql: &str) -> String {
    let c = db.connect();
    match run(db, c, sql.as_bytes(), vec![]) {
        Out::Rows(_, r) => r.iter().flatten().map(|v| String::from_utf8_lossy(&literal(v)).into_owned() + "|").collect(),
        _ => panic!(),
    }
}

#[test]
fn takes_what_is_ours() {
    let d = Dir::new("ours");
    made(&d.at("d"));
    let (mut db, _) = files::open(&d.at("d"), false).unwrap();
    let was = rows(&mut db, "SELECT * FROM t");
    let c = db.connect();
    let text = schemas(&mut (&mut db, c)).unwrap();
    drop(db);
    let (mut db, _) = adopt(&d.at("d")).unwrap();
    assert_eq!(rows(&mut db, "SELECT * FROM t"), was);
    // the schema makes the schema
    let (mut again, _) = files::create(&d.at("e"), SIZE).unwrap();
    let c = again.connect();
    for s in &text {
        run(&mut again, c, s, vec![]);
    }
    assert_eq!(schemas(&mut (&mut again, c)).unwrap(), text);
    assert_eq!(std::fs::read_dir(&d.0).unwrap().count(), 2);
}

/// Whatever statements led to it.
#[test]
fn takes_random_tables() {
    let d = Dir::new("random");
    for seed in 0..12 {
        let f = d.at(&format!("d{seed}"));
        let (mut db, _) = files::create(&f, SIZE).unwrap();
        let c = db.connect();
        let mut g = Gen::new(seed, Profile { big: seed % 4 == 1, long: seed % 4 == 2 });
        let mut good = 0;
        for i in 0..3 {
            let _ = db.run(c, Gen::create(i).as_bytes(), &vec![]);
        }
        for _ in 0..400 {
            good += db.run(c, g.next().ours.as_bytes(), &vec![]).is_ok() as u32;
        }
        assert!(good > 100, "{good}");
        drop(db);
        let (mut db, _) = adopt(&f).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        let c = db.connect();
        assert!(!schemas(&mut (&mut db, c)).unwrap().is_empty());
    }
}

/// Any one entry changed, added or taken away makes it a file that is refused, or one with other rows.
#[test]
fn takes_nothing_else() {
    let d = Dir::new("strange");
    made(&d.at("d"));
    let whole = std::fs::read(d.at("d")).unwrap();
    let (mut rng, mut refused, mut taken) = (Rng::new(5), 0, 0);
    let (mut db, _) = files::open(&d.at("d"), false).unwrap();
    let was = rows(&mut db, "SELECT * FROM t") + &rows(&mut db, OTHER);
    drop(db);
    for i in 0..60 {
        std::fs::write(d.at("d"), &whole).unwrap();
        let mut db = Database::open(FileDisk::open(&d.at("d")).unwrap()).ok().unwrap();
        let t = db.begin().unwrap();
        let all = db.scan(t, b"", None).unwrap();
        let (mut k, mut v) = all[rng.below(all.len() as u64) as usize].clone();
        let r = rng.below(u64::MAX);
        match i % 4 {
            0 => db.delete(t, &k).unwrap(),
            1 => {
                let n = k.len();
                k[r as usize % n] ^= 1 << (r >> 60);
                db.put(t, &k, &v).unwrap();
            }
            2 => {
                v.push(1);
                db.put(t, &k, &v).unwrap();
            }
            _ => {
                let n = v.len();
                if n == 0 {
                    continue;
                }
                v[r as usize % n] ^= 1 << (r >> 60);
                db.put(t, &k, &v).unwrap();
            }
        }
        db.commit(t).unwrap();
        drop(db);
        match adopt(&d.at("d")) {
            Err(_) => refused += 1,
            // the entry of a row without index entries, or with another value where no index looks: a database, but another one
            Ok((mut db, _)) => {
                taken += 1;
                assert_ne!(rows(&mut db, "SELECT * FROM t") + &rows(&mut db, OTHER), was, "{i} {k:?}");
            }
        }
    }
    assert!(refused > 40 && taken < 5, "{refused} {taken}");
    // keys and values that never were tables
    let mut db = Database::create(FileDisk::create(&d.at("kv"), 2000).unwrap(), 60).ok().unwrap();
    let t = db.begin().unwrap();
    db.put(t, b"k", b"v").unwrap();
    db.commit(t).unwrap();
    drop(db);
    assert!(adopt(&d.at("kv")).is_err());
    assert!(adopt(&d.at("nothing")).is_err());
}

/// What a file was made for: `open` refuses one for keys and values, `adopt` takes it if it holds tables, and copies say what their source says.
#[test]
fn a_file_says_what_it_was_made_for() {
    let d = Dir::new("content");
    let says = |n: &str| made_for(&FileDisk::open(&d.at(n)).unwrap());
    let bytes = |n: &str| std::fs::read(d.at(n)).unwrap();
    made(&d.at("d"));
    assert_eq!(says("d"), Some(Content::Tables));
    let mut db = Database::open(FileDisk::open(&d.at("d")).unwrap()).ok().unwrap();
    backup(&mut db, &d.at("d"), &d.at("copy")).unwrap();
    assert_eq!(says("copy"), Some(Content::Tables));
    // the same entries in a file made for keys and values
    let mut kv = Database::create(FileDisk::create(&d.at("kv"), 2000).unwrap(), 400).ok().unwrap();
    let (t, u) = (db.begin().unwrap(), kv.begin().unwrap());
    for (k, v) in db.scan(t, b"", None).unwrap() {
        kv.put(u, &k, &v).unwrap();
    }
    kv.commit(u).unwrap();
    backup(&mut kv, &d.at("kv"), &d.at("kv2")).unwrap();
    drop((db, kv));
    let was = bytes("kv");
    for n in ["kv", "kv2"] {
        assert_eq!(says(n), Some(Content::Pairs));
        assert!(files::open(&d.at(n), false).err().unwrap().contains("made for keys and values"));
        assert!(files::open(&d.at(n), true).is_err());
    }
    assert!(bytes("kv") == was, "a refusal wrote to the file");
    let (mut db, _) = adopt(&d.at("kv")).unwrap();
    let c = db.connect();
    backup(&mut (&mut db, c), &d.at("kv"), &d.at("sql")).unwrap();
    drop(db);
    assert_eq!((says("kv"), says("sql")), (Some(Content::Pairs), Some(Content::Tables)));
    compact(&d.at("copy")).unwrap();
    for n in ["copy", "sql"] {
        let (mut db, _) = files::open(&d.at(n), false).unwrap();
        assert_eq!(rows(&mut db, "SELECT x FROM t WHERE x = 'b'"), "'b'|");
    }
}
