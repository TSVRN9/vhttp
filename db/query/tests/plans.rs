//! What the plans are for: how many entries a statement reads. That it is no more than `cost` is proved; what `cost` is for a condition
//! is seen here.
use std::cell::Cell;
use std::rc::Rc;

use db_query::change::DbErr;
use db_query::exec::{Out, Session};
use db_query::map::{OrderedMap, Rows};
use db_query::refmap::RefMap;
use db_query::sem::SqlErr;
use db_query::val::Val;

/// A map that counts the entries it gives, and the calls that give none.
struct Counted {
    m: RefMap,
    n: Rc<Cell<usize>>,
}

impl OrderedMap for Counted {
    type Error = <RefMap as OrderedMap>::Error;
    type Base = <RefMap as OrderedMap>::Base;

    fn get(&mut self, key: &[u8]) -> Result<Option<Vec<u8>>, Self::Error> {
        self.n.set(self.n.get() + 1);
        self.m.get(key)
    }

    fn seek(&mut self, from: &[u8]) -> Result<Option<(Vec<u8>, Vec<u8>)>, Self::Error> {
        self.n.set(self.n.get() + 1);
        self.m.seek(from)
    }

    fn chunk(&mut self, from: &[u8], to: Option<&[u8]>, most: usize) -> Result<Rows, Self::Error> {
        let r = self.m.chunk(from, to, most)?;
        self.n.set(self.n.get() + r.rows.len().max(1));
        Ok(r)
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> Result<(), Self::Error> {
        self.m.put(key, val)
    }

    fn delete(&mut self, key: &[u8]) -> Result<(), Self::Error> {
        self.m.delete(key)
    }
}

struct Db {
    s: Session<Counted>,
    n: Rc<Cell<usize>>,
}

impl Db {
    /// `t` has the rows `(i, i % 100, i % 7)` for 2000 `i`, and an index on the second column; `few` has 3, 1500 and NULL.
    fn new() -> Db {
        let n = Rc::new(Cell::new(0));
        let mut db = Db { s: Session::empty(Counted { m: RefMap::new(), n: n.clone() }), n };
        db.ask("CREATE TABLE t (id INT PRIMARY KEY, a INT, b INT)");
        for i in 0..20 {
            let rows: Vec<String> = (i * 100..i * 100 + 100).map(|i| format!("({i}, {}, {})", i % 100, i % 7)).collect();
            db.ask(&format!("INSERT INTO t VALUES {}", rows.join(", ")));
        }
        db.ask("CREATE INDEX by_a ON t (a)");
        db.ask("CREATE TABLE few (k INT PRIMARY KEY, v INT)");
        db.ask("INSERT INTO few VALUES (1, 3), (2, 1500), (3, NULL)");
        db
    }

    /// The first column of the rows (or the count), and the entries read.
    fn ask(&mut self, sql: &str) -> (Vec<i64>, usize) {
        self.n.set(0);
        let r = match self.s.run(sql.as_bytes(), &vec![]) {
            Ok(Out::Rows(_, rows) | Out::Returned(_, rows)) => rows.iter().map(|r| if let Val::Int(i) = r[0] { i } else { -1 }).collect(),
            Ok(Out::Count(n)) => vec![n as i64],
            Ok(Out::Done) => vec![],
            Err(_) => panic!("{sql}"),
        };
        (r, self.n.get())
    }

    /// The rows are `want`, with at most `most` entries read.
    fn check(&mut self, sql: &str, want: &[i64], most: usize) {
        let (r, n) = self.ask(sql);
        assert_eq!(r, want, "{sql}");
        assert!(n <= most, "{sql}: {n} entries read");
    }
}

#[test]
fn a_choice_of_keys() {
    let mut db = Db::new();
    db.check("SELECT id FROM t WHERE id IN (1500, 3, 3, 4000)", &[3, 1500], 12);
    db.check("SELECT id FROM t WHERE id = 1500 OR id = 3 OR id = NULL", &[3, 1500], 12);
    db.check("SELECT id FROM t WHERE id IN (SELECT v FROM few)", &[3, 1500], 20);
    db.check("SELECT id FROM t WHERE id IN (SELECT v FROM few WHERE k = 2)", &[1500], 12);
    db.check("SELECT id FROM t WHERE id IN (SELECT v FROM few WHERE k = 9)", &[], 8);
    db.check("SELECT id FROM t WHERE b = 3 AND id IN (3, 4, 10)", &[3, 10], 14);
}

#[test]
fn a_choice_by_an_index() {
    let mut db = Db::new();
    // 20 rows for each value of `a`
    let (r, n) = db.ask("SELECT id FROM t WHERE a IN (5, 7)");
    assert_eq!(r.len(), 40);
    assert!(r.windows(2).all(|w| w[0] < w[1]) && n <= 100, "{n}");
    // by the index and by the primary key; 105 is found by both
    let (r, n) = db.ask("SELECT id FROM t WHERE a = 5 OR id IN (105, 106)");
    assert_eq!(r.len(), 21);
    assert!(n <= 60, "{n}");
    // a side that nothing narrows: the table is read
    let (r, n) = db.ask("SELECT id FROM t WHERE a = 5 OR b = 1");
    assert!(r.len() > 200 && n >= 2000, "{n}");
}

#[test]
fn a_choice_for_each_row_and_in_a_change() {
    let mut db = Db::new();
    db.check("SELECT id FROM few JOIN t ON t.id = few.v OR t.id = few.k WHERE few.k = 1", &[1, 3], 16);
    db.check("UPDATE t SET b = 9 WHERE id IN (8, 1009)", &[2], 20);
    db.check("DELETE FROM t WHERE id IN (8, 1009, 5000)", &[2], 24);
    db.check("SELECT COUNT(*) FROM t WHERE id IN (7, 8, 9, 1009)", &[2], 16);
}

/// `few` first, though `t` is written first: a table read whole for each row of the other is 2000 entries 3 times or 3 entries 2000 times.
#[test]
fn a_join_in_the_better_order() {
    let mut db = Db::new();
    db.check("SELECT id FROM t, few WHERE id = v", &[3, 1500], 24);
    db.check("SELECT id FROM t JOIN few ON t.id = few.v WHERE few.k = 2", &[1500], 16);
    // the order of the rows is that of the tables as written: by `id`, though `few` gives 1500 first
    db.ask("UPDATE few SET v = 1600 WHERE k = 1");
    db.check("SELECT id FROM t, few WHERE id = v", &[1500, 1600], 24);
    db.check("SELECT k FROM t, few WHERE id = v", &[2, 1], 24);
    db.check("SELECT k FROM few, t WHERE id = v", &[1, 2], 24);
    // three tables, the first two not linked to each other
    db.check("SELECT x.id FROM t x, t y, few WHERE x.id = y.b AND y.id = v", &[1500 % 7, 1600 % 7], 40);
}

/// With a LIMIT the tables are read as written, up to the row that is enough.
#[test]
fn a_join_with_a_limit() {
    let mut db = Db::new();
    db.check("SELECT id FROM t, few WHERE id < v LIMIT 2", &[0, 0], 30);
}

/// An error is the one that the order as written meets first.
#[test]
fn a_join_that_fails() {
    let mut db = Db::new();
    db.ask("CREATE TABLE big (k INT PRIMARY KEY, w INT)");
    db.ask("INSERT INTO big VALUES (1, 9223372036854775807), (2, 5)");
    let r = db.s.run(b"SELECT id FROM t, big WHERE id = k AND w + 1 > 0", &vec![]);
    assert!(matches!(r, Err(DbErr::Sql(SqlErr::OutOfRange))), "{:?}", r.is_ok());
}
