//! Runs statements on a `RefMap` in plain Rust: the results are proved, so this shows that the crate can be used from outside
//! Verus, and what the semantics says in cases worth seeing written out.
use db_query::change::DbErr;
use db_query::exec::{Out, Session};
use db_query::refmap::RefMap;
use db_query::sem::SqlErr;
use db_query::val::{Val, Value};

struct Db(Session<RefMap>);

impl Db {
    fn new(setup: &[&str]) -> Db {
        let mut db = Db(Session::empty(RefMap::new()));
        for s in setup {
            db.run(s, vec![]).unwrap_or_else(|e| panic!("{s}: {e}"));
        }
        db
    }

    fn run(&mut self, sql: &str, params: Vec<Value>) -> Result<String, String> {
        match self.0.run(sql.as_bytes(), &params) {
            Ok(Out::Done) => Ok("done".into()),
            Ok(Out::Count(n)) => Ok(n.to_string()),
            Ok(Out::Rows(_, rows) | Out::Returned(_, rows)) => Ok(rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(";")),
            Err(DbErr::Sql(e)) => Err(err(e).into()),
            Err(DbErr::Store(())) => Err("store".into()),
        }
    }

    fn rows(&mut self, sql: &str) -> String {
        self.run(sql, vec![]).unwrap_or_else(|e| panic!("{sql}: {e}"))
    }

    fn err(&mut self, sql: &str) -> String {
        self.run(sql, vec![]).expect_err(sql)
    }
}

fn show(v: &Value) -> String {
    match v {
        Val::Null => "null".into(),
        Val::Bool(b) => b.to_string(),
        Val::Int(i) => i.to_string(),
        Val::Text(t) => String::from_utf8_lossy(t).into_owned(),
    }
}

fn err(e: SqlErr) -> &'static str {
    match e {
        SqlErr::Syntax => "syntax",
        SqlErr::Unique => "unique",
        SqlErr::NotNull => "not null",
        SqlErr::WrongType => "type",
        SqlErr::BadText => "bad text",
        SqlErr::NoSuchParam => "param",
        SqlErr::NoSuchTable => "table",
        SqlErr::NoSuchColumn => "column",
        SqlErr::DuplicateColumn => "duplicate",
        SqlErr::IndexExists => "index exists",
        SqlErr::Check => "check",
        SqlErr::ForeignKey => "foreign key",
        SqlErr::NoSuchIndex => "no index",
        SqlErr::NotGrouped => "not grouped",
        SqlErr::OutOfRange => "range",
        SqlErr::DivisionByZero => "zero",
        SqlErr::PrimaryKey => "primary key",
        SqlErr::TxnControl => "txn",
        SqlErr::TooMany => "too many",
        SqlErr::WrongCount => "count",
        _ => "other",
    }
}

const T: &[&str] = &["CREATE TABLE t (id INT PRIMARY KEY, n INT)", "INSERT INTO t VALUES (2, 20), (1, 10), (3, NULL)"];

#[test]
fn a_failed_statement_changes_nothing() {
    let mut db = Db::new(T);
    assert_eq!(db.err("INSERT INTO t VALUES (7, 0), (8, 0), (1, 0)"), "unique");
    assert_eq!(db.err("INSERT INTO t VALUES (7, 0), (NULL, 0)"), "not null");
    assert_eq!(db.err("UPDATE t SET id = 5"), "unique");
    assert_eq!(db.err("UPDATE t SET n = 1 / (id - 2)"), "zero");
    assert_eq!(db.rows("SELECT * FROM t"), "1,10;2,20;3,null");
}

#[test]
fn keys_may_move_within_an_update() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("UPDATE t SET id = id + 1"), "3");
    assert_eq!(db.rows("UPDATE t SET id = 6 - id"), "3");
    assert_eq!(db.rows("SELECT id, n FROM t"), "2,null;3,20;4,10");
}

#[test]
fn a_false_conjunct_hides_an_error_whatever_the_order() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("SELECT id FROM t WHERE 1 / (id - 2) < 5 AND id > 2"), "3");
    assert_eq!(db.rows("SELECT id FROM t WHERE id > 2 AND 1 / (id - 2) < 5"), "3");
    assert_eq!(db.err("SELECT id FROM t WHERE 1 / (id - 2) < 5"), "zero");
}

#[test]
fn parameters() {
    let mut db = Db::new(T);
    let sql = "SELECT id FROM t WHERE id >= $1 LIMIT $2";
    assert_eq!(db.run(sql, vec![Val::Int(2), Val::Int(1)]), Ok("2".into()));
    assert_eq!(db.run(sql, vec![Val::Int(2)]), Err("param".into()));
    assert_eq!(db.run(sql, vec![Val::Text(b"x".to_vec()), Val::Int(1)]), Err("type".into()));
    assert_eq!(db.run(sql, vec![Val::Int(2), Val::Int(-1)]), Err("range".into()));
}

#[test]
fn text_keys_keep_their_order_and_zero_bytes() {
    let mut db = Db::new(&["CREATE TABLE s (k TEXT, i INT, PRIMARY KEY (k, i))"]);
    for (k, i) in [("b", 1), ("a\0", 0), ("a", 2), ("a", -1), ("", 9), ("a\0b", 0)] {
        db.run("INSERT INTO s VALUES ($1, $2)", vec![Val::Text(k.as_bytes().to_vec()), Val::Int(i)]).unwrap();
    }
    assert_eq!(db.rows("SELECT i, k FROM s"), "9,;-1,a;2,a;0,a\0;0,a\0b;1,b");
    assert_eq!(db.rows("SELECT i FROM s WHERE k = 'a' AND i > 0"), "2");
    assert_eq!(db.rows("SELECT i FROM s WHERE 'a' < k"), "0;0;1");
}

#[test]
fn groups_and_joins() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE e (a INT, b INT, PRIMARY KEY (a, b))");
    db.rows("INSERT INTO e VALUES (1, 2), (1, 3), (2, 3)");
    assert_eq!(db.rows("SELECT x.id, y.id FROM t x JOIN e ON a = x.id JOIN t y ON b = y.id"), "1,2;1,3;2,3");
    assert_eq!(db.rows("SELECT a, COUNT(*) AS c FROM e GROUP BY a ORDER BY c"), "2,1;1,2");
    assert_eq!(db.rows("SELECT COUNT(*), SUM(n), MIN(n) FROM t WHERE id > 5"), "0,null,null");
    assert_eq!(db.err("SELECT a, b FROM e GROUP BY a"), "not grouped");
}

#[test]
fn what_is_refused() {
    let mut db = Db::new(T);
    assert_eq!(db.err("CREATE TABLE x (a INT)"), "primary key");
    assert_eq!(db.err("SELECT * FROM t; SELECT * FROM t"), "syntax");
    assert_eq!(db.err("SELECT id FROM t WHERE id = 'a'"), "type");
    assert_eq!(db.err("SELECT 9223372036854775807 + 1"), "range");
    assert_eq!(db.err("BEGIN"), "txn");
    db.rows("DROP TABLE t");
    assert_eq!(db.err("SELECT * FROM t"), "table");
}

#[test]
fn deep_nesting_is_a_syntax_error_and_not_a_crash() {
    let mut db = Db::new(&[]);
    let nest = |n: usize| format!("SELECT {}1{}", "(".repeat(n), ")".repeat(n));
    assert_eq!(db.rows(&nest(50)), "1");
    assert_eq!(db.err(&nest(100_000)), "syntax");
    assert_eq!(db.err(&format!("SELECT {}1", "NOT ".repeat(100_000))), "syntax");
}

#[test]
fn indexes_are_kept() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("CREATE INDEX i ON t (n, id)"), "done");
    assert_eq!(db.rows("CREATE INDEX j ON t (n)"), "done");
    assert_eq!(db.rows("INSERT INTO t VALUES (9, 20), (8, 20), (4, -5)"), "3");
    // rows come in primary-key order, whatever they are found by
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 20"), "2;8;9");
    assert_eq!(db.rows("SELECT id FROM t WHERE n < 20"), "1;4");
    assert_eq!(db.rows("SELECT id FROM t WHERE n <= 20 AND n > -5"), "1;2;8;9");
    assert_eq!(db.rows("SELECT id FROM t WHERE n IS NULL"), "3");
    assert_eq!(db.rows("SELECT id FROM t WHERE n IS NOT NULL LIMIT 2"), "1;2");
    assert_eq!(db.rows("UPDATE t SET n = 30 WHERE n = 20 AND id > 2"), "2");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 20"), "2");
    assert_eq!(db.rows("DELETE FROM t WHERE n = 30"), "2");
    assert_eq!(db.rows("SELECT id FROM t WHERE n >= 20"), "2");
    assert_eq!(db.err("UPDATE t SET id = 1, n = 77 WHERE n = 20"), "unique");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 77"), "");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 20"), "2");
    assert_eq!(db.rows("DROP TABLE t"), "done");
    db.rows("CREATE TABLE t (id INT PRIMARY KEY, n INT)");
    db.rows("CREATE INDEX i ON t (n)");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 20"), "");
}

#[test]
fn index_definitions() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE e (a INT PRIMARY KEY, b TEXT)");
    db.rows("CREATE INDEX i ON t (n)");
    db.rows("CREATE INDEX i ON e (b, a)"); // names are the table's own
    assert_eq!(db.err("CREATE INDEX i ON t (id)"), "index exists");
    assert_eq!(db.err("CREATE INDEX k ON t (x)"), "column");
    assert_eq!(db.err("CREATE INDEX k ON t (n, n)"), "duplicate");
    assert_eq!(db.err("CREATE INDEX k ON x (n)"), "table");
    assert_eq!(db.err("CREATE INDEX k ON t ()"), "syntax");
    assert_eq!(db.err("DROP INDEX k ON t"), "no index");
    assert_eq!(db.rows("DROP INDEX i ON t"), "done");
    assert_eq!(db.err("DROP INDEX i ON t"), "no index");
    db.rows("INSERT INTO e VALUES (1, 'x'), (2, NULL)");
    assert_eq!(db.rows("SELECT a FROM e WHERE b = 'x'"), "1");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = 10"), "1");
}

#[test]
fn joins_by_an_index() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE e (k INT PRIMARY KEY, a INT)");
    db.rows("INSERT INTO e VALUES (1, 2), (2, NULL), (3, 1), (4, 2)");
    let q = "SELECT id, k FROM t JOIN e ON a = id WHERE n IS NOT NULL";
    let before = db.rows(q);
    db.rows("CREATE INDEX i ON e (a)");
    assert_eq!(db.rows(q), before);
    assert_eq!(before, "1,3;2,1;2,4");
}

/// Whether there is an index never shows, in errors either.
#[test]
fn a_null_conjunct_hides_an_error_with_an_index_or_without() {
    let mut db = Db::new(T);
    for _ in 0..2 {
        assert_eq!(db.rows("SELECT id FROM t WHERE 1 / (id - 3) < 5 AND n > 0"), "1;2");
        assert_eq!(db.err("SELECT id FROM t WHERE 1 / (id - 2) < 5 AND n > 0"), "zero");
        let _ = db.run("CREATE INDEX i ON t (n)", vec![]);
    }
}

#[test]
fn long_values_in_an_index() {
    let long = |n: usize, t: &str| format!("{}{t}", "x".repeat(n));
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, s TEXT, n INT)", "CREATE INDEX i ON t (s, n)"]);
    let vals = [long(5000, "b"), long(5000, "a"), long(231, ""), long(232, ""), long(5000, "b"), long(233, "")];
    for (i, v) in vals.iter().enumerate() {
        assert_eq!(db.rows(&format!("INSERT INTO t VALUES ({i}, '{v}', {i})")), "1");
    }
    for _ in 0..2 {
        assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s = '{}'", vals[0])), "0;4");
        assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s = '{}' AND n > 0", vals[0])), "4");
        assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s < '{}'", vals[0])), "1;2;3;5");
        assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s <= '{}'", vals[3])), "2;3");
        assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s > '{}' AND s < 'y'", vals[3])), "0;1;4;5");
        db.rows("DROP INDEX i ON t");
        db.rows("CREATE INDEX i ON t (s, n)");
    }
    assert_eq!(db.rows("UPDATE t SET s = 'x' WHERE id = 4"), "1");
    assert_eq!(db.rows(&format!("SELECT id FROM t WHERE s = '{}'", vals[0])), "0");
    assert_eq!(db.rows(&format!("DELETE FROM t WHERE s = '{}'", vals[1])), "1");
    assert_eq!(db.rows("SELECT id FROM t WHERE s >= 'x'"), "0;2;3;4;5");
    let name = "n".repeat(65);
    assert_eq!(db.err(&format!("CREATE INDEX {name} ON t (s)")), "too many");
    assert_eq!(db.err(&format!("CREATE TABLE {name} (a INT PRIMARY KEY)")), "too many");
}

#[test]
fn unique_indexes() {
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, a INT, s TEXT)", "INSERT INTO t VALUES (1, 1, 'x'), (2, 1, 'y'), (3, NULL, 'y')"]);
    assert_eq!(db.err("CREATE UNIQUE INDEX i ON t (a)"), "unique");
    assert_eq!(db.err("DROP INDEX i ON t"), "no index");
    db.rows("CREATE UNIQUE INDEX i ON t (a, s)");
    assert_eq!(db.err("INSERT INTO t VALUES (4, 1, 'y')"), "unique");
    assert_eq!(db.err("INSERT INTO t VALUES (4, 2, 'z'), (5, 2, 'z')"), "unique");
    // a NULL is the same as nothing
    assert_eq!(db.rows("INSERT INTO t VALUES (4, NULL, 'y'), (5, 2, 'x')"), "2");
    // checked at the end of the statement
    assert_eq!(db.rows("UPDATE t SET a = a + 1"), "5");
    assert_eq!(db.err("UPDATE t SET s = 'x'"), "unique");
    assert_eq!(db.rows("SELECT id, a, s FROM t"), "1,2,x;2,2,y;3,null,y;4,null,y;5,3,x");
    db.rows("DROP INDEX i ON t");
    assert_eq!(db.rows("INSERT INTO t VALUES (6, 2, 'y')"), "1");
}

#[test]
fn unique_long_values() {
    let long = |t: &str| format!("{}{t}", "x".repeat(4000));
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, s TEXT UNIQUE)"]);
    db.rows(&format!("INSERT INTO t VALUES (1, '{}'), (2, '{}')", long("a"), long("b")));
    assert_eq!(db.err(&format!("INSERT INTO t VALUES (3, '{}')", long("b"))), "unique");
    assert_eq!(db.rows(&format!("INSERT INTO t VALUES (3, '{}')", long("c"))), "1");
    assert_eq!(db.rows(&format!("INSERT INTO t VALUES (4, '{}')", long(""))), "1");
}

#[test]
fn unique_constraints() {
    let mut db = Db::new(&["CREATE TABLE t (a INT UNIQUE, b INT, c INT, UNIQUE (b, c), PRIMARY KEY (c), UNIQUE (a, b))"]);
    db.rows("INSERT INTO t VALUES (1, 1, 1)");
    assert_eq!(db.err("INSERT INTO t VALUES (1, 2, 2)"), "unique");
    assert_eq!(db.err("CREATE INDEX unique_3 ON t (a)"), "index exists");
    db.rows("DROP INDEX unique_1 ON t");
    db.rows("INSERT INTO t VALUES (1, 2, 2)");
    assert_eq!(db.err("INSERT INTO t VALUES (1, 2, 3)"), "unique");
    assert_eq!(db.err("CREATE TABLE u (a INT, PRIMARY KEY (a), PRIMARY KEY (a))"), "primary key");
    assert_eq!(db.err("CREATE TABLE u (a INT PRIMARY KEY, UNIQUE (b))"), "column");
}

#[test]
fn comparisons_that_are_no_operator() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("SELECT id FROM t WHERE n BETWEEN 10 AND 15 OR id IN (3, 7)"), "1;3");
    assert_eq!(db.rows("SELECT id FROM t WHERE n NOT BETWEEN 10 AND 15 AND id NOT IN (3, 7)"), "2");
    // a NULL in the list: not TRUE for what is not in it
    assert_eq!(db.rows("SELECT id FROM t WHERE id NOT IN (3, NULL)"), "");
    assert_eq!(db.rows("SELECT id IN (3, NULL) FROM t"), "null;null;true");
    assert_eq!(db.rows("SELECT 'a_%' LIKE 'a__', 'abc' LIKE 'A%', 'abc' LIKE '%c', '' LIKE '%', '' LIKE '_', NULL LIKE 'a'"), "true,false,true,true,false,null");
    assert_eq!(db.rows("SELECT 'a' NOT LIKE 'b' AND 1 IN (1) AND (2 BETWEEN 1 AND 2) = TRUE"), "true");
    assert_eq!(db.err("SELECT 1 IN ('a')"), "type");
    assert_eq!(db.err("SELECT 1 LIKE '1'"), "type");
    assert_eq!(db.err("SELECT 1 IN ()"), "syntax");
    assert_eq!(db.err("SELECT 1 BETWEEN 2"), "syntax");
    // a comparison of a comparison says which with parentheses (docs/db/stress.md, F3)
    for q in ["TRUE = 1 < 2", "1 < 2 = TRUE", "1 = 1 = TRUE", "NULL IS NULL = TRUE", "1 IN (1) = TRUE", "2 BETWEEN 1 AND 2 = TRUE", "'a' NOT LIKE 'b' = TRUE"] {
        assert_eq!(db.err(&format!("SELECT {q}")), "syntax", "{q}");
    }
    assert_eq!(db.rows("SELECT TRUE = (1 < 2), (1 < 2) = TRUE, 1 = 1 IS NULL, 1 < 2 AND 2 < 3, NOT 1 = 2"), "true,true,false,true,true");
    assert_eq!(db.err("SELECT 1 IN (1) IN (TRUE)"), "too many");
    assert_eq!(db.err("SELECT 1, 2 THEN 3"), "syntax");
}

#[test]
fn add_column() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE a (id INT PRIMARY KEY, s TEXT UNIQUE)");
    db.rows("CREATE TABLE b (id INT PRIMARY KEY)");
    db.rows("INSERT INTO b VALUES (7)");
    db.rows("INSERT INTO a VALUES (1, 'x'), (2, NULL)");
    db.rows("ALTER TABLE a ADD COLUMN n INT NOT NULL DEFAULT 5");
    db.rows("ALTER TABLE a ADD t TEXT");
    db.rows("INSERT INTO a (id, s) VALUES (3, 'y')");
    assert_eq!(db.rows("SELECT * FROM a"), "1,x,5,null;2,null,5,null;3,y,5,null");
    assert_eq!(db.err("INSERT INTO a (id, s) VALUES (4, 'x')"), "unique");
    db.rows("CREATE INDEX a_n ON a (n)");
    db.rows("UPDATE a SET n = 6 WHERE id = 2");
    assert_eq!(db.rows("SELECT id FROM a WHERE n = 5"), "1;3");
    assert_eq!(db.rows("SELECT * FROM b"), "7");
    assert_eq!(db.err("ALTER TABLE a ADD COLUMN n INT"), "duplicate");
    assert_eq!(db.err("ALTER TABLE a ADD COLUMN m INT NOT NULL"), "not null");
    db.rows("CREATE TABLE c (id INT PRIMARY KEY)");
    db.rows("ALTER TABLE c ADD COLUMN m INT NOT NULL");
    assert_eq!(db.err("INSERT INTO c (id) VALUES (1)"), "not null");
    assert_eq!(db.err("ALTER TABLE a ADD COLUMN m INT UNIQUE"), "unique");
    assert_eq!(db.err("ALTER TABLE a ADD COLUMN m INT DEFAULT 'q'"), "type");
    assert_eq!(db.err("ALTER TABLE z ADD COLUMN m INT"), "table");
}

#[test]
fn count_distinct() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE d (id INT PRIMARY KEY, g INT, s TEXT)");
    assert_eq!(db.rows("SELECT COUNT(DISTINCT s), COUNT(s) FROM d"), "0,0");
    db.rows("INSERT INTO d VALUES (1, 1, 'a'), (2, 1, 'a'), (3, 1, NULL), (4, 2, 'b'), (5, 2, 'a'), (6, 3, NULL)");
    assert_eq!(db.rows("SELECT COUNT(DISTINCT s), COUNT(s), COUNT(*), count(distinct g + 1) FROM d"), "2,4,6,3");
    assert_eq!(db.rows("SELECT g, COUNT(DISTINCT s) FROM d GROUP BY g ORDER BY g"), "1,1;2,2;3,0");
    assert_eq!(db.rows("SELECT g FROM d GROUP BY g HAVING COUNT(DISTINCT s) > 1"), "2");
}

#[test]
fn default() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE d (id INT PRIMARY KEY, n INT NOT NULL DEFAULT -1, s TEXT DEFAULT 'x' NOT NULL, b BOOL DEFAULT TRUE, z INT DEFAULT NULL UNIQUE)");
    db.rows("INSERT INTO d (id) VALUES (1), (2)");
    db.rows("INSERT INTO d (id, s, b) VALUES (3, 'y', NULL)");
    assert_eq!(db.rows("SELECT * FROM d"), "1,-1,x,true,null;2,-1,x,true,null;3,-1,y,null,null");
    assert_eq!(db.err("INSERT INTO d (id, n) VALUES (4, NULL)"), "not null");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY DEFAULT 'a')"), "type");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY DEFAULT 9223372036854775808)"), "range");
    db.rows("CREATE TABLE e (id INT DEFAULT -9223372036854775808 PRIMARY KEY, n INT)");
    db.rows("INSERT INTO e (n) VALUES (1)");
    assert_eq!(db.rows("SELECT * FROM e"), "-9223372036854775808,1");
    assert_eq!(db.err("CREATE TABLE f (id INT PRIMARY KEY DEFAULT 1 DEFAULT 2)"), "syntax");
    assert_eq!(db.err("CREATE TABLE f (id INT PRIMARY KEY DEFAULT 1 + 1)"), "syntax");
}

#[test]
fn left_join() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE u (k INT PRIMARY KEY, t INT, s TEXT)");
    db.rows("INSERT INTO u VALUES (1, 1, 'a'), (2, 1, 'b'), (3, 2, 'c'), (4, NULL, 'd')");
    assert_eq!(db.rows("SELECT t.id, s FROM t LEFT JOIN u ON u.t = t.id"), "1,a;1,b;2,c;3,null");
    assert_eq!(db.rows("SELECT * FROM t LEFT OUTER JOIN u ON u.t = t.id AND s = 'b'"), "1,10,2,1,b;2,20,null,null,null;3,null,null,null,null");
    // ON decides who is a partner, WHERE which rows stay
    assert_eq!(db.rows("SELECT t.id, s FROM t LEFT JOIN u ON u.t = t.id AND t.id = 2"), "1,null;2,c;3,null");
    assert_eq!(db.rows("SELECT t.id, s FROM t LEFT JOIN u ON u.t = t.id WHERE t.id = 2"), "2,c");
    assert_eq!(db.rows("SELECT t.id FROM t LEFT JOIN u ON u.t = t.id WHERE u.k IS NULL"), "3");
    assert_eq!(db.rows("SELECT t.id, COUNT(u.k) FROM t LEFT JOIN u ON u.t = t.id GROUP BY t.id"), "1,2;2,1;3,0");
    // tables after it
    assert_eq!(db.rows("SELECT t.id, s, x.id FROM t LEFT JOIN u ON u.t = t.id JOIN t x ON x.id = u.k"), "1,a,1;1,b,2;2,c,3");
    assert_eq!(db.rows("SELECT u.k, t.id, x.n FROM u LEFT JOIN t ON t.id = u.t LEFT JOIN t x ON x.id = t.id + 1"), "1,1,20;2,1,20;3,2,null;4,null,null");
    assert_eq!(db.rows("SELECT COUNT(*) FROM t CROSS JOIN u INNER JOIN t x ON x.id = t.id"), "12");
    assert_eq!(db.rows("SELECT t.id FROM t LEFT JOIN u ON u.k > 9 ORDER BY t.id DESC LIMIT 2"), "3;2");
    assert_eq!(db.err("SELECT 1 FROM t LEFT JOIN u"), "syntax");
    assert_eq!(db.err("SELECT 1 FROM t CROSS JOIN u ON 1 = 1"), "syntax");
    assert_eq!(db.err("SELECT 1 FROM t LEFT JOIN u ON x.n = 1 JOIN t x ON 1 = 1"), "column");
}

#[test]
fn rename_and_drop_column() {
    let mut db = Db::new(&["CREATE TABLE p (a TEXT, b INT DEFAULT 7, c INT, d INT UNIQUE, PRIMARY KEY (c, a))", "CREATE INDEX i ON p (d, b)", "CREATE INDEX j ON p (d, c)"]);
    db.rows("INSERT INTO p VALUES ('x', 1, 2, 5), ('y', 1, 2, 6), ('x', 2, 1, 7)");
    // a table by another name, with its rows and indexes
    db.rows("ALTER TABLE p RENAME TO q");
    assert_eq!(db.err("SELECT * FROM p"), "table");
    assert_eq!(db.rows("SELECT * FROM q"), "x,2,1,7;x,1,2,5;y,1,2,6");
    assert_eq!(db.rows("SELECT a FROM q WHERE d = 6"), "y");
    assert_eq!(db.err("INSERT INTO q VALUES ('z', 1, 1, 6)"), "unique");
    // a column by another name
    db.rows("ALTER TABLE q RENAME COLUMN a TO name");
    db.rows("ALTER TABLE q RENAME b TO to");
    assert_eq!(db.rows("SELECT name, to FROM q WHERE c = 1"), "x,2");
    db.rows("ALTER TABLE q RENAME to TO rename");
    db.rows("ALTER TABLE q RENAME rename TO b");
    assert_eq!(db.err("ALTER TABLE q RENAME b TO b"), "duplicate");
    assert_eq!(db.err("ALTER TABLE q RENAME nope TO x"), "column");
    // a column less: the index `i` had it and goes too, `j` and the UNIQUE one stay
    db.rows("ALTER TABLE q DROP COLUMN b");
    assert_eq!(db.rows("SELECT * FROM q"), "x,1,7;x,2,5;y,2,6");
    assert_eq!(db.err("DROP INDEX i ON q"), "no index");
    assert_eq!(db.rows("SELECT name FROM q WHERE d = 5 AND c = 2"), "x");
    assert_eq!(db.err("INSERT INTO q VALUES ('z', 1, 6)"), "unique");
    db.rows("DROP INDEX j ON q");
    db.rows("INSERT INTO q VALUES ('z', 1, 8)");
    assert_eq!(db.rows("SELECT name FROM q WHERE c = 1"), "x;z");
    // what is UNIQUE is so no more without its column
    db.rows("ALTER TABLE q DROP d");
    assert_eq!(db.rows("SELECT * FROM q"), "x,1;z,1;x,2;y,2");
    assert_eq!(db.err("ALTER TABLE q DROP c"), "primary key");
    assert_eq!(db.err("ALTER TABLE q DROP nope"), "column");
    assert_eq!(db.err("ALTER TABLE nope DROP c"), "table");
    db.rows("CREATE TABLE p (a INT PRIMARY KEY)");
    assert_eq!(db.err("ALTER TABLE p RENAME TO q"), "other");
    assert_eq!(db.err("ALTER TABLE p RENAME TO p"), "other");
    assert_eq!(db.err("ALTER TABLE p RENAME TO"), "syntax");
    assert_eq!(db.err("ALTER TABLE p DROP TO x"), "syntax");
}

#[test]
fn check_constraints() {
    let mut db = Db::new(&["CREATE TABLE p (id INT PRIMARY KEY, n INT CHECK (n > 0) DEFAULT 1, m INT DEFAULT 5 CHECK (m <> 7), s TEXT, CHECK (n < m OR s = 'any'), UNIQUE (s))"]);
    db.rows("INSERT INTO p VALUES (1, 1, 2, 'a'), (2, 9, 3, 'any')");
    assert_eq!(db.err("INSERT INTO p VALUES (3, 0, 2, 'b')"), "check");
    assert_eq!(db.err("INSERT INTO p VALUES (3, 1, 7, 'b')"), "check");
    assert_eq!(db.err("INSERT INTO p VALUES (3, 1, 2, 'b'), (4, 2, 2, 'c')"), "check");
    assert_eq!(db.rows("SELECT id FROM p"), "1;2");
    // NULL passes, and the DEFAULTs are tested as well
    db.rows("INSERT INTO p VALUES (3, NULL, 2, NULL)");
    assert_eq!(db.err("INSERT INTO p (id, m, s) VALUES (4, 1, 'q')"), "check");
    // the other statements that write rows
    assert_eq!(db.err("UPDATE p SET n = n - 1 WHERE id = 1"), "check");
    assert_eq!(db.err("INSERT INTO p SELECT id + 10, n, m, 'x' FROM p WHERE id = 2"), "check");
    assert_eq!(db.err("INSERT INTO p VALUES (1, 1, 2, 'z') ON CONFLICT (id) DO UPDATE SET n = 2"), "check");
    assert_eq!(db.err("INSERT INTO p VALUES (1, 0, 2, 'z') ON CONFLICT DO NOTHING"), "check");
    assert_eq!(db.rows("INSERT INTO p VALUES (1, 1, 2, 'z') ON CONFLICT (id) DO UPDATE SET m = 3"), "1");
    // a column by another name keeps its CHECKs, one that goes takes them with it
    db.rows("ALTER TABLE p RENAME COLUMN n TO k");
    assert_eq!(db.err("UPDATE p SET k = 0"), "check");
    db.rows("ALTER TABLE p DROP COLUMN m");
    assert_eq!(db.err("UPDATE p SET k = 0"), "check");
    db.rows("UPDATE p SET k = 100");
    db.rows("ALTER TABLE p RENAME TO q");
    assert_eq!(db.err("UPDATE q SET k = 0"), "check");
    db.rows("ALTER TABLE q ADD COLUMN z INT DEFAULT 4");
    assert_eq!(db.err("UPDATE q SET k = 0"), "check");
    assert_eq!(db.err("ALTER TABLE q ADD COLUMN y INT CHECK (y > 0)"), "check");
    db.rows("ALTER TABLE q DROP COLUMN k");
    // an error in a CHECK is the statement's
    db.rows("CREATE TABLE d (a INT PRIMARY KEY, CHECK (10 / a > 0))");
    assert_eq!(db.err("INSERT INTO d VALUES (0)"), "zero");
    assert_eq!(db.err("INSERT INTO d VALUES (11)"), "check");
    db.rows("INSERT INTO d VALUES (10)");
    // what a CHECK cannot be
    assert_eq!(db.err("CREATE TABLE e (a INT PRIMARY KEY, CHECK (b > 0))"), "column");
    assert_eq!(db.err("CREATE TABLE e (a INT PRIMARY KEY, CHECK (a))"), "type");
    assert_eq!(db.err("CREATE TABLE e (a INT PRIMARY KEY, CHECK (a > $1))"), "param");
    assert_eq!(db.err("CREATE TABLE e (a INT PRIMARY KEY, CHECK a > 0)"), "syntax");
    assert!(db.run("CREATE TABLE e (a INT PRIMARY KEY, CHECK (a > (SELECT 1)))", vec![]).is_err());
    assert!(db.run("CREATE TABLE e (a INT PRIMARY KEY, CHECK (COUNT(*) > 0))", vec![]).is_err());
}

#[test]
fn right_and_full_join() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE u (k INT PRIMARY KEY, t INT, s TEXT)");
    db.rows("INSERT INTO u VALUES (1, 1, 'a'), (2, 1, 'b'), (3, 7, 'c'), (4, NULL, 'd')");
    // the rows that are nobody's partner come last
    assert_eq!(db.rows("SELECT t.id, s FROM t RIGHT JOIN u ON u.t = t.id"), "1,a;1,b;null,c;null,d");
    assert_eq!(db.rows("SELECT t.id, s FROM t FULL OUTER JOIN u ON u.t = t.id"), "1,a;1,b;2,null;3,null;null,c;null,d");
    assert_eq!(db.rows("SELECT * FROM t RIGHT OUTER JOIN u ON FALSE WHERE k < 2"), "null,null,1,1,a");
    // WHERE sees the added rows, and tests nothing of it before
    assert_eq!(db.rows("SELECT s FROM t RIGHT JOIN u ON u.t = t.id WHERE t.id IS NULL"), "c;d");
    assert_eq!(db.rows("SELECT s FROM t RIGHT JOIN u ON u.t = t.id WHERE t.id = 2"), "");
    assert_eq!(db.rows("SELECT s FROM t FULL JOIN u ON u.t = t.id WHERE COALESCE(t.id, 5) = 5"), "c;d");
    // tables after it, and before
    assert_eq!(db.rows("SELECT t.id, s, x.id FROM t RIGHT JOIN u ON u.t = t.id JOIN t x ON x.id = u.k"), "1,a,1;1,b,2;null,c,3");
    assert_eq!(db.rows("SELECT t.id, k, x.id FROM t LEFT JOIN u ON u.t = t.id RIGHT JOIN t x ON x.id = t.id + 1"), "1,1,2;1,2,2;2,null,3;null,null,1");
    assert_eq!(db.rows("SELECT COUNT(*), COUNT(t.id), COUNT(k) FROM t FULL JOIN u ON u.t = t.id"), "6,4,4");
    // an empty side
    db.rows("CREATE TABLE e (i INT PRIMARY KEY)");
    assert_eq!(db.rows("SELECT i, t.id FROM e RIGHT JOIN t ON i = id"), "null,1;null,2;null,3");
    assert_eq!(db.rows("SELECT t.id, i FROM t RIGHT JOIN e ON i = id"), "");
    assert_eq!(db.rows("SELECT t.id, i FROM t FULL JOIN e ON i = id"), "1,null;2,null;3,null");
    // a key of two columns, not in front
    db.rows("CREATE TABLE p (a TEXT, b INT, c INT, PRIMARY KEY (c, a))");
    db.rows("INSERT INTO p VALUES ('x', 1, 2), ('y', 1, 2), ('x', 2, 1), ('z', 9, 0)");
    assert_eq!(db.rows("SELECT id, a, c FROM t RIGHT JOIN p ON b = id AND a = 'x'"), "1,x,2;2,x,1;null,z,0;null,y,2");
    assert_eq!(db.err("SELECT 1 FROM t RIGHT JOIN u"), "syntax");
    assert_eq!(db.err("SELECT 1 FROM t FULL u ON 1 = 1"), "syntax");
}

#[test]
fn distinct() {
    let mut db = Db::new(T);
    db.rows("INSERT INTO t VALUES (4, 10), (5, NULL)");
    assert_eq!(db.rows("SELECT DISTINCT n FROM t"), "null;10;20");
    assert_eq!(db.rows("SELECT DISTINCT n FROM t ORDER BY n DESC LIMIT 1"), "20");
    assert_eq!(db.rows("SELECT DISTINCT n AS k, 1 FROM t ORDER BY k LIMIT 1 OFFSET 1"), "10,1");
    assert_eq!(db.rows("SELECT DISTINCT * FROM t WHERE id > 3 ORDER BY id DESC"), "5,null;4,10");
    assert_eq!(db.rows("SELECT DISTINCT COUNT(*) FROM t GROUP BY n"), "1;2");
    assert_eq!(db.rows("SELECT DISTINCT n FROM t WHERE id > 9"), "");
    assert_eq!(db.err("SELECT DISTINCT n FROM t ORDER BY id"), "not grouped");
}

#[test]
fn case_and_functions() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("SELECT CASE WHEN n > 10 THEN 'big' WHEN n IS NULL THEN 'none' ELSE 'small' END FROM t"), "small;big;none");
    assert_eq!(db.rows("SELECT CASE id WHEN 1 THEN 10 WHEN 2 THEN 20 END FROM t"), "10;20;null");
    // only the arm that is taken counts
    assert_eq!(db.rows("SELECT CASE WHEN id = 3 THEN 0 ELSE 6 / (id - 3) END FROM t"), "-3;-6;0");
    assert_eq!(db.rows("SELECT COALESCE(n, id / 0) FROM t WHERE n > 0"), "10;20");
    assert_eq!(db.rows("SELECT COALESCE(n, id, 1 / 0), ABS(0 - id) FROM t WHERE id = 3"), "3,3");
    assert_eq!(db.rows("SELECT LENGTH('h\u{e9}'), LOWER('A\u{c9}'), UPPER('b')"), "2,a\u{c9},B");
    assert_eq!(db.rows("SELECT SUM(CASE WHEN n > 10 THEN 1 ELSE 0 END), CASE WHEN COUNT(*) > 2 THEN MAX(id) END FROM t"), "1,3");
    assert_eq!(db.err("SELECT ABS(-9223372036854775808)"), "range");
    assert_eq!(db.err("SELECT CASE WHEN TRUE THEN 1 ELSE 'a' END"), "type");
    assert_eq!(db.err("SELECT CASE WHEN 1 THEN 1 END"), "type");
    assert_eq!(db.err("SELECT CASE 1 ELSE 2 END"), "syntax");
    assert_eq!(db.err("SELECT nosuch(1)"), "syntax");
    // a function's name can still be a column's
    db.rows("CREATE TABLE u (length INT PRIMARY KEY)");
    assert_eq!(db.rows("SELECT length FROM u"), "");
}

#[test]
fn subqueries() {
    let mut db = Db::new(T);
    for s in ["CREATE TABLE u (id INT PRIMARY KEY, t INT, s TEXT)", "INSERT INTO u VALUES (1, 2, 'a'), (2, 2, 'b'), (3, 9, NULL)"] {
        db.rows(s);
    }
    assert_eq!(db.rows("SELECT id FROM t WHERE id IN (SELECT t FROM u)"), "2");
    assert_eq!(db.rows("SELECT id FROM t WHERE id NOT IN (SELECT t FROM u) ORDER BY id"), "1;3");
    assert_eq!(db.rows("SELECT id FROM t WHERE n = (SELECT MAX(n) FROM t)"), "2");
    assert_eq!(db.rows("SELECT (SELECT n FROM t WHERE id = 7), (SELECT COUNT(*) FROM u) + 1"), "null,4");
    assert_eq!(db.rows("SELECT COUNT(*) FROM t WHERE EXISTS (SELECT * FROM u WHERE s = 'b')"), "3");
    assert_eq!(db.rows("SELECT COUNT(*) FROM t WHERE NOT EXISTS (SELECT * FROM u WHERE s = 'b')"), "0");
    // a NULL in the list: then no value is surely not in it
    assert_eq!(db.rows("SELECT 1 IN (SELECT n FROM t), 10 IN (SELECT n FROM t), 1 NOT IN (SELECT n FROM t)"), "null,true,null");
    assert_eq!(db.rows("SELECT NULL IN (SELECT n FROM t WHERE id > 9), NULL IN (SELECT id FROM t)"), "false,null");
    // one inside another, and in the other statements
    assert_eq!(db.rows("SELECT s FROM u WHERE t IN (SELECT id FROM t WHERE n = (SELECT MAX(n) FROM t)) ORDER BY s"), "a;b");
    assert_eq!(db.rows("UPDATE t SET n = (SELECT SUM(id) FROM u) WHERE id IN (SELECT t FROM u)"), "1");
    assert_eq!(db.rows("INSERT INTO t VALUES ((SELECT MAX(id) + 1 FROM t), 0)"), "1");
    assert_eq!(db.rows("SELECT * FROM t"), "1,10;2,6;3,null;4,0");
    // the whole statement sees the table as it was
    assert_eq!(db.rows("DELETE FROM t WHERE n < (SELECT MAX(n) FROM t)"), "2");
    assert_eq!(db.rows("SELECT id FROM t"), "1;3");
}

#[test]
fn subqueries_that_are_refused() {
    let mut db = Db::new(T);
    assert_eq!(db.err("SELECT (SELECT n FROM t)"), "count");
    assert_eq!(db.err("SELECT (SELECT id, n FROM t WHERE id = 1)"), "count");
    assert_eq!(db.err("SELECT 1 IN (SELECT * FROM t)"), "count");
    assert_eq!(db.err("SELECT 'a' IN (SELECT id FROM t)"), "type");
    assert_eq!(db.err("SELECT id FROM t WHERE (SELECT id FROM t WHERE id = 1)"), "type");
    assert_eq!(db.err("SELECT id FROM t WHERE EXISTS (SELECT id FROM t;)"), "syntax");
    assert_eq!(db.err("SELECT id FROM t WHERE id IN (SELECT id FROM t"), "syntax");
    assert_eq!(db.err("SELECT EXISTS (1)"), "syntax");
    // a column of the query around it: not in IN, ON, nor over groups, nor outside a SELECT
    assert_eq!(db.err("SELECT id FROM t x WHERE id IN (SELECT id FROM t y WHERE y.n = x.n)"), "column");
    assert_eq!(db.err("SELECT x.id FROM t x JOIN t z ON EXISTS (SELECT * FROM t y WHERE y.n = x.n)"), "column");
    assert_eq!(db.err("SELECT n, (SELECT 1 FROM t y WHERE y.n = x.n) FROM t x GROUP BY n"), "not grouped");
    assert_eq!(db.err("SELECT id FROM t WHERE EXISTS (SELECT nope FROM t)"), "column");
    // an aggregate of the query around it
    assert_eq!(db.err("SELECT (SELECT MAX(x.n) FROM t y) FROM t x"), "not grouped");
    // refused though no row is there to run it for
    assert_eq!(db.err("SELECT id FROM t x WHERE id > 99 AND (SELECT id, n FROM t y WHERE y.n = x.n) = 1"), "count");
    let many = |n: usize| format!("SELECT 0{}", " + (SELECT 1)".repeat(n));
    assert_eq!(db.rows(&many(64)), "64");
    assert_eq!(db.err(&many(65)), "syntax");
}

#[test]
fn correlated_subqueries() {
    let mut db = Db::new(T);
    for s in ["CREATE TABLE u (id INT PRIMARY KEY, t INT, s TEXT)", "INSERT INTO u VALUES (1, 2, 'a'), (2, 2, 'b'), (3, 1, 'c')"] {
        db.rows(s);
    }
    assert_eq!(db.rows("SELECT id FROM t WHERE EXISTS (SELECT * FROM u WHERE u.t = t.id)"), "1;2");
    assert_eq!(db.rows("SELECT id FROM t WHERE NOT EXISTS (SELECT * FROM u WHERE t = t.id)"), "3");
    assert_eq!(db.rows("SELECT id, (SELECT COUNT(*) FROM u WHERE u.t = t.id) AS n FROM t ORDER BY 2 DESC, id"), "2,2;1,1;3,0");
    assert_eq!(db.rows("SELECT SUM((SELECT COUNT(*) FROM u WHERE u.t = t.id)) FROM t"), "3");
    // the greatest of each
    assert_eq!(db.rows("SELECT id FROM u x WHERE id = (SELECT MAX(id) FROM u y WHERE y.t = x.t)"), "2;3");
    // a name means the nearest
    assert_eq!(db.rows("SELECT id FROM t WHERE EXISTS (SELECT * FROM u WHERE id = 3 AND s = 'c')"), "1;2;3");
    // two deep, over the one between
    assert_eq!(
        db.rows("SELECT id FROM t x WHERE EXISTS (SELECT * FROM u WHERE u.t = x.id AND EXISTS (SELECT * FROM u z WHERE z.t = x.id AND z.id > u.id))"),
        "2"
    );
    assert_eq!(db.rows("SELECT x.id, y.id FROM t x LEFT JOIN u y ON y.t = x.id WHERE (SELECT n FROM t z WHERE z.id = y.t) = 20"), "2,1;2,2");
    // two rows where a value should be, for one of the rows; another conjunct leaves that out
    assert_eq!(db.err("SELECT (SELECT id FROM u WHERE u.t = t.id) FROM t"), "count");
    assert_eq!(db.rows("SELECT (SELECT id FROM u WHERE u.t = t.id) FROM t WHERE id <> 2"), "3;null");
}

#[test]
fn correlated_subqueries_in_changes() {
    let mut db = Db::new(T);
    for s in ["CREATE TABLE u (id INT PRIMARY KEY, t INT, s TEXT)", "INSERT INTO u VALUES (1, 2, 'a'), (2, 2, 'b'), (3, 1, 'c'), (4, 9, 'd')"] {
        db.rows(s);
    }
    assert_eq!(db.rows("UPDATE t SET n = (SELECT COUNT(*) FROM u WHERE u.t = t.id) WHERE EXISTS (SELECT * FROM u WHERE u.t = t.id) RETURNING id, n"), "1,1;2,2");
    assert_eq!(db.rows("SELECT * FROM t"), "1,1;2,2;3,null");
    // keys move, and each subquery sees the table as it was
    assert_eq!(db.err("UPDATE t SET id = id + (SELECT COUNT(*) FROM t y WHERE y.id >= t.id)"), "unique");
    assert_eq!(db.rows("UPDATE t SET id = id + (SELECT COUNT(*) FROM t y WHERE y.id <= t.id)"), "3");
    assert_eq!(db.rows("SELECT * FROM t"), "2,1;4,2;6,null");
    assert_eq!(db.rows("DELETE FROM u WHERE NOT EXISTS (SELECT * FROM t WHERE t.id = u.id) RETURNING *"), "1,2,a;3,1,c");
    assert_eq!(db.rows("DELETE FROM t WHERE 1 = (SELECT COUNT(*) FROM u WHERE u.id = t.id)"), "2");
    assert_eq!(db.err("DELETE FROM u WHERE (SELECT id FROM t WHERE q = u.id) = 1"), "column");
    assert_eq!(db.err("DELETE FROM x WHERE (SELECT id FROM t WHERE t.id = x.id) = 1"), "table");
    assert_eq!(db.err("UPDATE u SET s = (SELECT n FROM t WHERE t.id = u.id)"), "type");
}

#[test]
fn order_by_the_number_of_a_column() {
    let mut db = Db::new(T);
    assert_eq!(db.rows("SELECT n, id FROM t ORDER BY 2 DESC"), "null,3;20,2;10,1");
    assert_eq!(db.rows("SELECT * FROM t ORDER BY 2 DESC"), "2,20;1,10;3,null");
    assert_eq!(db.rows("SELECT n % 20, COUNT(*) FROM t GROUP BY n ORDER BY 1"), "null,1;0,1;10,1");
    assert_eq!(db.err("SELECT n, id FROM t ORDER BY 3"), "column");
    assert_eq!(db.err("SELECT * FROM t ORDER BY 0"), "column");
}

#[test]
fn insert_from_a_query() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE s (k INT NOT NULL PRIMARY KEY, x INT DEFAULT 7, y TEXT, UNIQUE (x))");
    assert_eq!(db.rows("INSERT INTO s SELECT id, n, NULL FROM t WHERE n > 10"), "1");
    assert_eq!(db.rows("INSERT INTO s (y, k) SELECT 'a', id + 10 FROM t WHERE id = (SELECT MIN(id) FROM t)"), "1");
    assert_eq!(db.rows("SELECT * FROM s"), "2,20,null;11,7,a");
    // the rows are read before any is put in
    assert_eq!(db.rows("INSERT INTO s (k, x) SELECT k + 100, x + 100 FROM s ORDER BY k DESC LIMIT 5"), "2");
    assert_eq!(db.rows("SELECT k, x FROM s"), "2,20;11,7;102,120;111,107");
    // refused before the query runs
    assert_eq!(db.err("INSERT INTO s SELECT id, n FROM t"), "count");
    assert_eq!(db.err("INSERT INTO s (k, y) SELECT id, 1 / 0 FROM t"), "type");
    assert_eq!(db.err("INSERT INTO s SELECT id, z, NULL FROM t"), "column");
    assert_eq!(db.err("INSERT INTO z SELECT id FROM t"), "table");
    // all or nothing
    assert_eq!(db.err("INSERT INTO s (k, x) SELECT id + 50, 20 / id FROM t ORDER BY id"), "unique");
    assert_eq!(db.rows("SELECT COUNT(*) FROM s"), "4");
}

#[test]
fn sums_and_averages() {
    let mut db = Db::new(&["CREATE TABLE d (id INT PRIMARY KEY, g INT, n INT)"]);
    // of nothing
    assert_eq!(db.rows("SELECT AVG(n), SUM(DISTINCT n), AVG(DISTINCT n), COUNT(DISTINCT n) FROM d"), "null,null,null,0");
    db.rows("INSERT INTO d VALUES (1, 1, 5), (2, 1, 5), (3, 1, -4), (4, 2, NULL), (5, 3, -7), (6, 3, -8)");
    assert_eq!(db.rows("SELECT SUM(DISTINCT n), COUNT(DISTINCT n), AVG(n), AVG(DISTINCT n) FROM d"), "-14,4,-1,-3");
    // NULLs do not count, and the quotient is rounded toward zero, as by `/`
    assert_eq!(db.rows("SELECT g, AVG(n), avg(distinct n) FROM d GROUP BY g HAVING AVG(n) IS NULL OR AVG(n) < 3 ORDER BY 1"), "1,2,0;2,null,null;3,-7,-7");
    assert_eq!(db.rows("SELECT SUM(n) / COUNT(n), AVG(n) FROM d WHERE g = 3"), "-7,-7");
    // the total need not fit for an average
    db.rows("INSERT INTO d VALUES (7, 4, 9223372036854775807), (8, 4, 9223372036854775805)");
    assert_eq!(db.rows("SELECT AVG(n), AVG(DISTINCT n) FROM d WHERE g = 4"), "9223372036854775806,9223372036854775806");
    assert_eq!(db.err("SELECT SUM(DISTINCT n) FROM d WHERE g = 4"), "range");
    assert_eq!(db.err("SELECT AVG(n > 1) FROM d"), "type");
    assert_eq!(db.err("SELECT MIN(DISTINCT n) FROM d"), "syntax");
}

#[test]
fn unions() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE s (k INT NOT NULL PRIMARY KEY, y TEXT)");
    assert_eq!(db.rows("INSERT INTO s VALUES (1, 'a'), (3, 'b'), (5, NULL)"), "3");
    // ALL keeps every row, in the order of the SELECTs; without it each row is there once
    assert_eq!(db.rows("SELECT id FROM t UNION ALL SELECT k FROM s"), "1;2;3;1;3;5");
    assert_eq!(db.rows("SELECT k FROM s UNION SELECT id FROM t;"), "1;2;3;5");
    assert_eq!(db.rows("SELECT NULL UNION SELECT NULL UNION SELECT 1"), "null;1");
    // from the left
    assert_eq!(db.rows("SELECT 1 UNION SELECT 1 UNION ALL SELECT 1"), "1;1");
    assert_eq!(db.rows("SELECT 1 UNION ALL SELECT 1 UNION SELECT 1"), "1");
    // the end is of the whole, and its columns are called as in the first
    assert_eq!(db.rows("SELECT id AS x, n FROM t UNION ALL SELECT k, 0 FROM s ORDER BY x DESC, n LIMIT 3 OFFSET 1"), "3,null;3,0;2,20");
    assert_eq!(db.rows("SELECT id FROM t UNION SELECT k FROM s ORDER BY id * -1 LIMIT 2"), "5;3");
    assert_eq!(db.err("SELECT id FROM t UNION SELECT k FROM s ORDER BY k"), "column");
    assert_eq!(db.err("SELECT id FROM t UNION SELECT k FROM s ORDER BY 2"), "column");
    assert_eq!(db.err("SELECT id FROM t LIMIT 1 UNION SELECT k FROM s"), "syntax");
    // as many columns, of the same types; NULL fits any
    assert_eq!(db.err("SELECT id FROM t UNION SELECT k, y FROM s"), "count");
    assert_eq!(db.err("SELECT id FROM t UNION SELECT y FROM s"), "type");
    assert_eq!(db.err("SELECT NULL UNION SELECT 1 UNION SELECT 'a'"), "type");
    assert_eq!(db.rows("SELECT NULL UNION ALL SELECT y FROM s WHERE k = 1"), "null;a");
    // where a SELECT can stand
    assert_eq!(db.rows("SELECT id FROM t WHERE n IN (SELECT 10 UNION SELECT 20)"), "1;2");
    assert_eq!(db.rows("SELECT id, (SELECT k FROM s WHERE k = id UNION SELECT 9 WHERE id = 2) FROM t"), "1,1;2,9;3,3");
    assert_eq!(db.rows("SELECT id FROM t WHERE EXISTS (SELECT 1 FROM s WHERE k = t.id UNION ALL SELECT 1 WHERE n = 20)"), "1;2;3");
    assert_eq!(db.rows("INSERT INTO s SELECT id + 10, 'u' FROM t UNION SELECT 1, 'v' ON CONFLICT (k) DO UPDATE SET y = excluded.y"), "4");
    assert_eq!(db.rows("SELECT k FROM s WHERE y = 'v' OR y = 'u'"), "1;11;12;13");
    let two = vec![Val::Int(1), Val::Int(2)];
    assert_eq!(db.run("SELECT id FROM t WHERE id = $1 UNION SELECT k FROM s WHERE k = $1 LIMIT $2", two), Ok("1".into()));
}

#[test]
fn upserts() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE s (k INT NOT NULL PRIMARY KEY, x INT, y TEXT, UNIQUE (x))");
    assert_eq!(db.rows("INSERT INTO s VALUES (1, 10, 'a'), (2, 20, 'b')"), "2");
    // nothing, for a key or for any row in the way
    assert_eq!(db.rows("INSERT INTO s VALUES (1, 11, 'c'), (3, 30, 'c') ON CONFLICT (k) DO NOTHING"), "1");
    assert_eq!(db.rows("INSERT INTO s VALUES (7, 10, 'd'), (1, 70, 'd') ON CONFLICT DO NOTHING"), "0");
    assert_eq!(db.rows("SELECT * FROM s"), "1,10,a;2,20,b;3,30,c");
    // names alone are the table's, `excluded` is the proposed row
    assert_eq!(db.rows("INSERT INTO s VALUES (1, 5, 'n'), (4, 40, 'n') ON CONFLICT (k) DO UPDATE SET x = x + excluded.x, y = excluded.y"), "2");
    assert_eq!(db.rows("SELECT * FROM s"), "1,15,n;2,20,b;3,30,c;4,40,n");
    // the columns of a UNIQUE index, a condition, the key itself
    assert_eq!(db.rows("INSERT INTO s (k, x) VALUES (9, 20), (8, 30) ON CONFLICT (x) DO UPDATE SET k = excluded.k WHERE s.y = 'b';"), "1");
    assert_eq!(db.rows("SELECT * FROM s"), "1,15,n;3,30,c;4,40,n;9,20,b");
    // a row can be changed twice, and one just put in too
    assert_eq!(db.rows("INSERT INTO s (k) VALUES (5), (5), (5) ON CONFLICT (k) DO UPDATE SET x = COALESCE(x, 0) + 1"), "3");
    assert_eq!(db.rows("SELECT x FROM s WHERE k = 5"), "2");
    // from a query, with subqueries and parameters
    assert_eq!(db.rows("INSERT INTO s (k, x) SELECT id, n FROM t WHERE id < 2 ON CONFLICT (k) DO UPDATE SET x = (SELECT MAX(id) FROM t) + excluded.x"), "1");
    assert_eq!(db.rows("SELECT k, x FROM s WHERE k < 3"), "1,13");
}

#[test]
fn an_upsert_that_fails() {
    let mut db = Db::new(T);
    db.rows("CREATE TABLE s (k INT NOT NULL PRIMARY KEY, x INT, y TEXT, UNIQUE (x))");
    db.rows("CREATE INDEX s_y ON s (y)");
    assert_eq!(db.rows("INSERT INTO s VALUES (1, 10, 'a'), (2, 20, 'b'), (3, 30, 'c')"), "3");
    let all = "1,10,a;2,20,b;3,30,c";
    // a row in the way in other columns; what came before is undone
    let up = "ON CONFLICT (k) DO UPDATE SET x = excluded.x, y = 'z'";
    assert_eq!(db.err(&format!("INSERT INTO s VALUES (1, 11, 'q'), (5, 50, 'q'), (2, 21, 'q'), (5, 51, 'q'), (6, 30, 'q') {up}")), "unique");
    assert_eq!(db.rows("SELECT * FROM s"), all);
    assert_eq!(db.err(&format!("INSERT INTO s VALUES (1, 11, 'q'), (2, 11, 'q') {up}")), "unique");
    assert_eq!(db.err("INSERT INTO s VALUES (4, 1, 'q'), (1, 0, 'q') ON CONFLICT (k) DO UPDATE SET x = 1 / excluded.x"), "zero");
    assert_eq!(db.err("INSERT INTO s VALUES (4, 1, 'q'), (NULL, 0, 'q') ON CONFLICT DO NOTHING"), "not null");
    assert_eq!(db.rows("SELECT * FROM s"), all);
    assert_eq!(db.rows("SELECT k FROM s WHERE y = 'c'"), "3");
    assert_eq!(db.rows("SELECT k FROM s WHERE y = 'z'"), "");
    // told before any row is looked at
    assert_eq!(db.err("INSERT INTO s VALUES (9, 9, 'q') ON CONFLICT (y) DO NOTHING"), "no index");
    assert_eq!(db.err("INSERT INTO s VALUES (9, 9, 'q') ON CONFLICT DO UPDATE SET x = 1"), "no index");
    assert_eq!(db.err("INSERT INTO s VALUES (9, 9, 'q') ON CONFLICT (z) DO NOTHING"), "column");
    assert_eq!(db.err("INSERT INTO s VALUES (9, 9, 'q') ON CONFLICT (k) DO UPDATE SET x = excluded.z"), "column");
    assert_eq!(db.err("INSERT INTO s VALUES (9, 9, 'q') ON CONFLICT (k) DO UPDATE SET x = 'a'"), "type");
    assert_eq!(db.err("INSERT INTO z VALUES (9) ON CONFLICT DO NOTHING"), "table");
    for bad in ["ON CONFLICT", "ON CONFLICT DO", "ON CONFLICT () DO NOTHING", "ON CONFLICT (k) DO UPDATE x = 1", "ON x DO NOTHING"] {
        assert_eq!(db.err(&format!("INSERT INTO s VALUES (9, 9, 'q') {bad}")), "syntax", "{bad}");
    }
    // the words are no keywords
    db.rows("CREATE TABLE do (conflict INT PRIMARY KEY, nothing INT)");
    assert_eq!(db.rows("INSERT INTO do VALUES (1, 2) ON CONFLICT (conflict) DO NOTHING"), "1");
}

#[test]
fn foreign_keys() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE p (id INT PRIMARY KEY, n TEXT)");
    db.rows("CREATE TABLE c (id INT PRIMARY KEY, p INT REFERENCES p, up INT REFERENCES c (id))");
    // the parent must be there at the end of the statement, unless a column is NULL
    assert_eq!(db.err("INSERT INTO c VALUES (1, 7, NULL)"), "foreign key");
    db.rows("INSERT INTO p VALUES (7, 'a'), (8, 'b')");
    assert_eq!(db.rows("INSERT INTO c VALUES (1, 7, 2), (2, NULL, 1), (3, 8, 3)"), "3");
    assert_eq!(db.err("UPDATE c SET p = 9 WHERE id = 1"), "foreign key");
    assert_eq!(db.err("INSERT INTO c SELECT 4, 9, NULL"), "foreign key");
    // neither can the parent go, nor its key
    assert_eq!(db.err("DELETE FROM p WHERE id = 7"), "foreign key");
    assert_eq!(db.err("UPDATE p SET id = 9 WHERE id = 7"), "foreign key");
    assert_eq!(db.rows("UPDATE p SET n = 'z' WHERE id = 7"), "1");
    assert_eq!(db.err("DELETE FROM c WHERE id = 1"), "foreign key");
    assert_eq!(db.err("INSERT INTO p VALUES (7, 'c') ON CONFLICT (id) DO UPDATE SET id = 9"), "foreign key");
    assert_eq!(db.err("INSERT INTO c VALUES (5, 7, NULL), (1, 0, 0) ON CONFLICT (id) DO UPDATE SET p = 5"), "foreign key");
    assert_eq!(db.rows("SELECT * FROM p"), "7,z;8,b");
    assert_eq!(db.rows("SELECT * FROM c"), "1,7,2;2,null,1;3,8,3");
    // rows that name each other go together, and a key can go and come within one statement
    assert_eq!(db.rows("DELETE FROM c WHERE id < 3"), "2");
    assert_eq!(db.rows("UPDATE p SET id = 15 - id"), "2");
    assert_eq!(db.rows("INSERT INTO c VALUES (4, 9, NULL), (4, 0, 4) ON CONFLICT (id) DO UPDATE SET p = 8"), "2");
    // the tables
    assert_eq!(db.err("DROP TABLE p"), "foreign key");
    assert_eq!(db.err("ALTER TABLE p RENAME TO q"), "foreign key");
    assert_eq!(db.err("ALTER TABLE c RENAME TO q"), "foreign key");
    assert_eq!(db.err("ALTER TABLE c DROP COLUMN up"), "foreign key");
    assert_eq!(db.err("ALTER TABLE p ADD x INT REFERENCES c"), "foreign key");
    db.rows("ALTER TABLE p DROP COLUMN n");
    db.rows("ALTER TABLE p RENAME id TO nr");
    assert_eq!(db.err("DELETE FROM p"), "foreign key");
    db.rows("DROP TABLE c");
    db.rows("DROP TABLE p");
}

#[test]
fn on_delete_cascade() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE p (id INT PRIMARY KEY)");
    db.rows("CREATE TABLE c (id INT PRIMARY KEY, p INT REFERENCES p ON DELETE CASCADE, up INT REFERENCES c (id) ON DELETE CASCADE)");
    db.rows("CREATE INDEX c_up ON c (up)");
    db.rows("CREATE TABLE g (id INT PRIMARY KEY, c INT REFERENCES c ON DELETE CASCADE)");
    db.rows("CREATE TABLE k (id INT PRIMARY KEY, g INT REFERENCES g ON DELETE NO ACTION)");
    db.rows("INSERT INTO p VALUES (1), (2), (3)");
    // 11 and 12 name each other, 13 hangs on 12, 14 on itself
    db.rows("INSERT INTO c VALUES (11, 1, 12), (12, NULL, 11), (13, 2, 12), (14, 2, 14), (15, 3, NULL)");
    db.rows("INSERT INTO g VALUES (21, 13), (22, 14), (23, 15), (24, NULL)");
    // all goes that hangs on row 1; the count and RETURNING are of the rows deleted
    db.rows("INSERT INTO k VALUES (31, 21)");
    assert_eq!(db.err("DELETE FROM p WHERE id = 1"), "foreign key");
    assert_eq!(db.rows("SELECT COUNT(*) FROM c"), "5");
    assert_eq!(db.rows("SELECT id FROM c WHERE up = 12 ORDER BY id"), "11;13");
    db.rows("DELETE FROM k");
    assert_eq!(db.rows("DELETE FROM p WHERE id = 1 RETURNING id"), "1");
    assert_eq!(db.rows("SELECT id FROM c ORDER BY id"), "14;15");
    assert_eq!(db.rows("SELECT id FROM c WHERE up = 12"), "");
    assert_eq!(db.rows("SELECT id FROM g ORDER BY id"), "22;23;24");
    // with a subquery that waits
    assert_eq!(db.rows("DELETE FROM p WHERE EXISTS (SELECT 1 FROM c WHERE c.p = p.id AND c.up = c.id)"), "1");
    assert_eq!(db.rows("SELECT id FROM g ORDER BY id"), "23;24");
    // only DELETE does it
    assert_eq!(db.err("UPDATE p SET id = 9 WHERE id = 3"), "foreign key");
    assert_eq!(db.rows("DELETE FROM p"), "1");
    assert_eq!(db.rows("SELECT id FROM c"), "");
    assert_eq!(db.rows("SELECT id FROM g"), "24");
    for act in ["SET NULL", "SET DEFAULT", "RESTRICT"] {
        assert_eq!(db.err(&format!("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES p ON DELETE {act})")), "syntax");
    }
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES p ON UPDATE CASCADE)"), "syntax");
}

#[test]
fn foreign_keys_of_several_columns() {
    let mut db = Db::new(&[]);
    db.rows("CREATE TABLE p (a INT, b TEXT, PRIMARY KEY (b, a))");
    db.rows("CREATE TABLE c (id INT PRIMARY KEY, x TEXT, y INT, FOREIGN KEY (y, x) REFERENCES p (a, b))");
    db.rows("CREATE TABLE d (id INT PRIMARY KEY, x TEXT, y INT, FOREIGN KEY (x, y) REFERENCES p)");
    db.rows("INSERT INTO p VALUES (1, 'q')");
    for t in ["c", "d"] {
        assert_eq!(db.rows(&format!("INSERT INTO {t} VALUES (1, 'q', 1), (2, 'r', NULL)")), "2");
        assert_eq!(db.err(&format!("INSERT INTO {t} VALUES (3, 'q', 2)")), "foreign key");
    }
    db.rows("DROP TABLE c");
    assert_eq!(db.err("DELETE FROM p"), "foreign key");
    db.rows("DROP TABLE d");
    assert_eq!(db.rows("DELETE FROM p"), "1");
    // what a foreign key can name
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES z)"), "table");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES p)"), "count");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES p (a))"), "no index");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES p (z))"), "column");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT, FOREIGN KEY (z) REFERENCES e)"), "column");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x TEXT REFERENCES e)"), "type");
    assert_eq!(db.err("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES e (id) ON)"), "syntax");
    db.rows("CREATE TABLE e (id INT PRIMARY KEY, x INT REFERENCES e, y INT NOT NULL REFERENCES e (id))");
    assert_eq!(db.rows("INSERT INTO e VALUES (1, 2, 2), (2, NULL, 1)"), "2");
    db.rows("DROP TABLE e");
}

#[test]
fn if_needed() {
    let mut db = Db::new(T);
    let n = db.rows("SELECT COUNT(*) FROM t");
    assert_eq!(db.rows("CREATE TABLE IF NOT EXISTS t (id INT PRIMARY KEY)"), "done");
    assert_eq!(db.rows("SELECT COUNT(*) FROM t"), n);
    assert_eq!(db.rows("create table if not exists u (id INT PRIMARY KEY);"), "done");
    assert_eq!(db.rows("SELECT * FROM u"), "");
    assert_eq!(db.rows("DROP TABLE IF EXISTS u"), "done");
    assert_eq!(db.rows("DROP TABLE IF EXISTS u"), "done");
    assert_eq!(db.err("DROP TABLE u"), "table");
    for u in ["", "UNIQUE "] {
        assert_eq!(db.rows(&format!("CREATE {u}INDEX IF NOT EXISTS i ON t (id)")), "done");
        assert_eq!(db.rows(&format!("CREATE {u}INDEX IF NOT EXISTS i ON t (id)")), "done");
        assert_eq!(db.err(&format!("CREATE {u}INDEX i ON t (id)")), "index exists");
        assert_eq!(db.rows("DROP INDEX IF EXISTS i ON t"), "done");
        assert_eq!(db.rows("DROP INDEX IF EXISTS i ON t"), "done");
    }
    // only what the words say is forgiven
    assert_eq!(db.err("DROP INDEX IF EXISTS i ON u"), "table");
    assert_eq!(db.err("CREATE INDEX IF NOT EXISTS i ON t (x)"), "column");
    assert_eq!(db.err("CREATE TABLE IF NOT EXISTS u (id INT)"), "primary key");
    for s in ["CREATE TABLE IF EXISTS t (id INT PRIMARY KEY)", "DROP TABLE IF NOT EXISTS t", "DROP TABLE t IF EXISTS", "CREATE TABLE IF NOT t (id INT PRIMARY KEY)", "DELETE IF EXISTS FROM t"] {
        assert_eq!(db.err(s), "syntax", "{s}");
    }
    // `if` can be a name
    assert_eq!(db.rows("CREATE TABLE if (if INT PRIMARY KEY)"), "done");
    assert_eq!(db.rows("DROP TABLE IF EXISTS if"), "done");
    assert_eq!(db.err("DROP TABLE if"), "table");
}

#[test]
fn returning() {
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, n INT DEFAULT 7, s TEXT)", "CREATE UNIQUE INDEX t_s ON t (s)"]);
    assert_eq!(db.rows("INSERT INTO t (id, s) VALUES (2, 'b'), (1, 'a') RETURNING *"), "2,7,b;1,7,a");
    assert_eq!(db.rows("INSERT INTO t SELECT id + 2, n, UPPER(s) FROM t ORDER BY id RETURNING id, t.n * 2 AS d"), "3,14;4,14");
    // the new rows of UPDATE, the old ones of DELETE
    assert_eq!(db.rows("UPDATE t SET n = n + id WHERE id < 3 RETURNING id, n"), "1,8;2,9");
    assert_eq!(db.rows("UPDATE t SET id = id + 10 WHERE id = 4 RETURNING id"), "14");
    assert_eq!(db.rows("DELETE FROM t WHERE id > 2 returning s, id;"), "A,3;B,14");
    assert_eq!(db.rows("DELETE FROM t WHERE id > 2 RETURNING *"), "");
    // subqueries see what was before
    assert_eq!(db.rows("DELETE FROM t WHERE id = 1 RETURNING (SELECT COUNT(*) FROM t)"), "2");
    assert_eq!(db.rows("SELECT * FROM t"), "2,9,b");
    // whatever is wrong, nothing is written
    for (s, e) in [
        ("INSERT INTO t VALUES (5, 5, 'e') RETURNING 1 / (id - 5)", "zero"),
        ("UPDATE t SET n = 0 RETURNING 1 / n", "zero"),
        ("DELETE FROM t RETURNING 1 / (n - 9)", "zero"),
        ("INSERT INTO t VALUES (5, 5, 'e') RETURNING x", "column"),
        ("INSERT INTO t VALUES (5, 5, 'b') RETURNING id", "unique"),
        ("DELETE FROM u RETURNING *", "table"),
        ("DELETE FROM t RETURNING COUNT(*)", "other"),
        ("DELETE FROM t RETURNING", "syntax"),
        ("DELETE FROM t RETURNING *, id", "syntax"),
        ("SELECT * FROM t RETURNING id", "syntax"),
        ("DROP TABLE t RETURNING id", "syntax"),
    ] {
        assert_eq!(db.err(s), e, "{s}");
        assert_eq!(db.rows("SELECT * FROM t"), "2,9,b");
    }
}

#[test]
fn returning_from_an_upsert() {
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, n INT)", "INSERT INTO t VALUES (1, 1), (2, 2)"]);
    // the rows as they are written: those that DO NOTHING passes over, or WHERE, are not among them
    assert_eq!(db.rows("INSERT INTO t VALUES (1, 5), (3, 3) ON CONFLICT DO NOTHING RETURNING *"), "3,3");
    assert_eq!(db.rows("INSERT INTO t VALUES (2, 5), (4, 4), (4, 6) ON CONFLICT (id) DO UPDATE SET n = t.n + excluded.n RETURNING id, n"), "2,7;4,4;4,10");
    assert_eq!(db.rows("INSERT INTO t VALUES (1, 5), (2, 5) ON CONFLICT (id) DO UPDATE SET n = 0 WHERE n > 1 RETURNING id"), "2");
    // all is undone when a row cannot be given back
    assert_eq!(db.err("INSERT INTO t VALUES (9, 9), (1, 5) ON CONFLICT (id) DO UPDATE SET n = 0 RETURNING 1 / n"), "zero");
    assert_eq!(db.rows("SELECT * FROM t"), "1,1;2,0;3,3;4,10");
}

#[test]
fn texts_and_casts() {
    let mut db = Db::new(&["CREATE TABLE t (id INT PRIMARY KEY, s TEXT, n INT)", "INSERT INTO t VALUES (1, 'h\u{e9}llo', 7), (2, NULL, -12)"]);
    let one = |db: &mut Db, e: &str| db.rows(&format!("SELECT {e} FROM t WHERE id = 1"));
    assert_eq!(db.rows("SELECT s || '-' || s, 'n' || CAST(n AS TEXT) FROM t"), "h\u{e9}llo-h\u{e9}llo,n7;null,n-12");
    assert_eq!(db.err("SELECT s || n FROM t"), "type");
    // places count characters, from 1; a place before the first is passed over, as in PostgreSQL
    assert_eq!(one(&mut db, "SUBSTR(s, 2, 2), SUBSTR(s, 4), SUBSTRING(s, 0, 2), SUBSTR(s, -3, 5), SUBSTR(s, 9)"), "\u{e9}l,lo,h,h,");
    assert_eq!(db.err("SELECT SUBSTR(s, 1, -1) FROM t"), "range");
    assert_eq!(one(&mut db, "REPLACE(s, 'l', 'LL'), REPLACE('aaa', 'aa', 'b'), REPLACE(s, '', 'x')"), "h\u{e9}LLLLo,ba,h\u{e9}llo");
    assert_eq!(one(&mut db, "TRIM('  a b ') || '|', LTRIM('  a ') || '|', RTRIM('  a ') || '|'"), "a b|,a |,  a|");
    assert_eq!(one(&mut db, "NULLIF(n, 7), NULLIF(n, 8), NULLIF(s, NULL), NULLIF(NULL, 1)"), "null,7,h\u{e9}llo,null");
    assert_eq!(one(&mut db, "CAST(' +42 ' AS INT), CAST('-9223372036854775808' AS INT), CAST(n AS INT), CAST(n > 1 AS INT)"), "42,-9223372036854775808,7,1");
    assert_eq!(one(&mut db, "CAST(n > 1 AS TEXT), CAST('F' AS BOOLEAN), CAST(0 AS BOOLEAN), CAST(' true' AS BOOLEAN), CAST(NULL AS INT)"), "true,false,false,true,null");
    for bad in ["CAST('' AS INT)", "CAST('1x' AS INT)", "CAST('- 1' AS INT)", "CAST('99999999999999999999x' AS INT)", "CAST('yes' AS BOOLEAN)"] {
        assert_eq!(db.err(&format!("SELECT {bad} FROM t")), "bad text", "{bad}");
    }
    assert_eq!(db.err("SELECT CAST('99999999999999999999999999999999999999999999999999' AS INT) FROM t"), "range");
    for bad in ["SUBSTR(s)", "REPLACE(s, 'a')", "NULLIF(1, 2, 3)", "CAST(s)", "CAST(s, INT)", "LOWER(s AS TEXT)", "INT", "s AS INT + 1", "(1 AS INT)"] {
        assert_eq!(db.err(&format!("SELECT {bad} FROM t")), "syntax", "{bad}");
    }
    // in a CHECK, which is kept with the table; and as names, which they stay
    db.run("CREATE TABLE u (cast TEXT PRIMARY KEY CHECK (TRIM(cast) = cast AND SUBSTR(cast, 1, 1) || 'x' <> 'ax' AND CAST(cast AS INT) > 3))", vec![]).unwrap();
    assert_eq!(db.err("INSERT INTO u VALUES (' 5')"), "check");
    assert_eq!(db.err("INSERT INTO u VALUES ('3')"), "check");
    db.run("INSERT INTO u VALUES ('5')", vec![]).unwrap();
    assert_eq!(db.rows("SELECT cast FROM u"), "5");
}
