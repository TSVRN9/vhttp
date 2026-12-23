//! The compiled database under power cuts at random device operations: after every one, opening it finds each acknowledged
//! commit, and the unacknowledged one whole or not at all. And once on a real file. The proofs carry the guarantee.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk_file::FileDisk;
use db_query::map::OrderedMap;
use db_query::exec::Out;
use db_query::val::{Val, Value};
use db_txn::db::TxnDb;
use dbkv::copy::{Content, Flushes};
use dbkv::db::{create, create_as, open, Db};
use dbkv::sql::SqlMap;
use dbkv::session::{Fail, Sql};
use dbspec::seams::DbError;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

type Model = BTreeMap<Vec<u8>, Vec<u8>>;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// A block: what is durable and the writes since, the last being what it reads as. Once a crash came among them (`loose`) each
/// read may find any of them, or a mix, and the next something else, until the block is written again.
struct Block {
    may: Vec<Vec<u8>>,
    loose: bool,
}

/// A machine with one device.
struct Machine {
    disk: Vec<Block>,
    /// Blocks written since the last flush.
    since: Vec<usize>,
    /// Device operations until the power goes.
    fuse: Option<u64>,
    ops: u64,
    rng: Rng,
}

impl Machine {
    fn new(blocks: usize, seed: u64) -> Rc<RefCell<Machine>> {
        let disk = (0..blocks).map(|_| Block { may: vec![vec![0; BLOCK]], loose: false }).collect();
        Rc::new(RefCell::new(Machine { disk, since: vec![], fuse: None, ops: 0, rng: Rng(seed) }))
    }

    fn tick(&mut self) -> Result<(), IoError> {
        self.ops += 1;
        match &mut self.fuse {
            Some(0) => Err(IoError),
            Some(n) => {
                *n -= 1;
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// Power back on: of each unflushed write it stays open what reached the medium.
    fn crash(&mut self) {
        for b in std::mem::take(&mut self.since) {
            self.disk[b].loose = true;
        }
        self.fuse = None;
    }

    fn read(&mut self, b: usize) -> Vec<u8> {
        let Block { may, loose } = &self.disk[b];
        if !loose {
            return may.last().unwrap().clone();
        }
        let n = may.len() as u64;
        let mut x = may[self.rng.below(n) as usize].clone();
        if self.rng.below(3) == 0 {
            for i in 0..BLOCK {
                x[i] = may[self.rng.below(n) as usize][i];
            }
        }
        x
    }
}

#[derive(Clone)]
struct Sim(Rc<RefCell<Machine>>);

impl Disk for Sim {
    fn blocks(&self) -> u64 {
        self.0.borrow().disk.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let mut m = self.0.borrow_mut();
        if m.fuse == Some(0) {
            return Err(IoError);
        }
        Ok(m.read(b as usize))
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let mut m = self.0.borrow_mut();
        let r = m.tick();
        // the write that fails may still land
        m.since.push(b as usize);
        let x = &mut m.disk[b as usize];
        x.may.push(data.to_vec());
        x.loose = false;
        r
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let mut m = self.0.borrow_mut();
        m.tick()?;
        for b in std::mem::take(&mut m.since) {
            let may = &mut m.disk[b].may;
            may.drain(..may.len() - 1);
        }
        Ok(())
    }
}

fn contents<D: Disk>(db: &mut Db<D>) -> Result<Model, DbError> {
    let t = db.begin()?;
    let all = db.scan(t, b"", None);
    db.abort(t);
    Ok(all?.into_iter().collect())
}

/// Random writes into transaction `t` and into the model.
fn fill<D: Disk>(db: &mut Db<D>, t: u64, m: &mut Model, rng: &mut Rng) {
    for _ in 0..1 + rng.below(12) {
        let k = format!("k{}", rng.below(150)).into_bytes();
        if rng.below(3) == 0 {
            db.write(t, k.clone(), None);
            m.remove(&k);
        } else {
            let n = if rng.below(20) == 0 { rng.below(20_000) } else { rng.below(700) };
            let v = vec![rng.below(256) as u8; n as usize];
            db.write(t, k.clone(), Some(v.clone()));
            m.insert(k, v);
        }
    }
}

fn soak(seed: u64, k: Flushes) {
    let m = Machine::new(700, seed);
    let mut rng = Rng(seed * 7919 + 1);
    let mut db = create_as(Sim(m.clone()), 100, Content::Tables, k).unwrap_or_else(|e| panic!("create: {e:?}"));
    // to open a log of one flush takes a write to each of its blocks
    let open_for = if k == Flushes::One { 600 } else { 20 };
    let mut now = Model::new();
    let (mut commits, mut kept) = (0, 0);
    for _ in 0..60 {
        m.borrow_mut().fuse = Some(rng.below(250));
        let next = loop {
            let mut next = now.clone();
            let Ok(t) = db.begin() else { unreachable!() };
            fill(&mut db, t, &mut next, &mut rng);
            if rng.below(8) == 0 {
                db.abort(t);
                continue;
            }
            match db.commit(t) {
                Ok(()) => {
                    now = next;
                    commits += 1;
                }
                Err(DbError::Io) => break next,
                // a page the transaction needs to read, with the power gone: nothing happened
                Err(DbError::Read(_)) => {
                    assert_eq!(m.borrow().fuse, Some(0));
                    break now.clone();
                }
                Err(e) => panic!("{e:?}"),
            }
        };
        drop(db);
        // the power may go again while it recovers
        loop {
            m.borrow_mut().crash();
            if rng.below(2) == 0 {
                m.borrow_mut().fuse = Some(rng.below(open_for));
            }
            if let Ok(d) = open(Sim(m.clone())) {
                db = d;
                break;
            }
            assert_eq!(m.borrow().fuse, Some(0));
        }
        m.borrow_mut().fuse = None;
        let found = contents(&mut db).unwrap();
        assert!(found == now || found == next, "seed {seed}: neither the state before the crash nor the one after");
        kept += (found == next && found != now) as u32;
        now = found;
    }
    assert!(commits > 100, "{commits}");
    assert!(kept > 0);
}

#[test]
fn power_cuts_lose_nothing_acknowledged() {
    std::thread::scope(|s| {
        for seed in 1..=4 {
            s.spawn(move || soak(seed, Flushes::Two));
            s.spawn(move || soak(seed, Flushes::One));
        }
    });
}

#[test]
fn conflicts_and_the_query_map() {
    let m = Machine::new(351, 5);
    let mut db = create(Sim(m.clone()), 100).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (db.begin().unwrap(), db.begin().unwrap());
    // write skew: each reads what the other writes
    assert_eq!(SqlMap::new(&mut db, a).get(b"x").unwrap(), None);
    assert_eq!(SqlMap::new(&mut db, b).get(b"y").unwrap(), None);
    SqlMap::new(&mut db, a).put(b"y", b"1").unwrap();
    SqlMap::new(&mut db, b).put(b"x", b"1").unwrap();
    assert_eq!(SqlMap::new(&mut db, a).seek(b"").unwrap(), Some((b"y".to_vec(), b"1".to_vec())));
    db.commit(a).unwrap();
    assert!(matches!(db.commit(b), Err(DbError::Conflict)));
    assert_eq!(contents(&mut db).unwrap(), Model::from([(b"y".to_vec(), b"1".to_vec())]));
    let t = db.begin().unwrap();
    db.write(t, b"big".to_vec(), Some(vec![7; 50_000]));
    db.commit(t).unwrap();
    assert_eq!(contents(&mut db).unwrap()[&b"big"[..]], vec![7; 50_000]);
    // more than the log takes at once, and a key over the limit
    for (k, n) in [(3, 1_000_000), (512, 1)] {
        let t = db.begin().unwrap();
        db.write(t, vec![0; k], Some(vec![0; n]));
        assert!(matches!(db.commit(t), Err(DbError::TooBig | DbError::Full)));
        assert_eq!(contents(&mut db).unwrap().len(), 2);
    }
}

#[test]
fn a_file() {
    let dir = std::env::temp_dir().join(format!("dbkv-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let p = dir.join("db");
    let mut db: TxnDb<_> = create(FileDisk::create(&p, 420).unwrap(), 100).unwrap_or_else(|e| panic!("{e:?}"));
    let mut now = Model::new();
    let mut rng = Rng(9);
    for _ in 0..3 {
        for _ in 0..20 {
            let t = db.begin().unwrap();
            fill(&mut db, t, &mut now, &mut rng);
            db.commit(t).unwrap();
        }
        drop(db);
        db = open(FileDisk::open(&p).unwrap()).unwrap_or_else(|e| panic!("{:?}", e.why));
        assert_eq!(contents(&mut db).unwrap(), now);
    }
    // until it is full; then the file is made longer
    let mut blocks = 420;
    for i in 0..600u32 {
        let (k, v) = (i.to_be_bytes().to_vec(), vec![i as u8; 900]);
        loop {
            let t = db.begin().unwrap();
            db.write(t, k.clone(), Some(v.clone()));
            match db.commit(t) {
                Ok(()) => break,
                Err(DbError::Full) => {
                    drop(db);
                    blocks += 50;
                    FileDisk::grow(&p, blocks).unwrap();
                    db = open(FileDisk::open(&p).unwrap()).unwrap_or_else(|e| panic!("{:?}", e.why));
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        now.insert(k, v);
    }
    assert!(blocks > 420);
    assert_eq!(contents(&mut db).unwrap(), now);
    drop(db);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// The answer as text.
fn ask<D: Disk>(db: &mut Sql<D>, c: usize, sql: &str) -> String {
    match db.run(c, sql.as_bytes(), &vec![]) {
        Ok(Out::Done) => "done".into(),
        Ok(Out::Count(n)) => format!("{n}"),
        Ok(Out::Rows(_, rows)) | Ok(Out::Returned(_, rows)) => {
            let one = |v: &Value| match v {
                Val::Null => "null".into(),
                Val::Bool(b) => b.to_string(),
                Val::Int(i) => i.to_string(),
                Val::Text(t) => String::from_utf8_lossy(t).into_owned(),
            };
            rows.iter().map(|r| r.iter().map(one).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(";")
        }
        Err(Fail::Sql(_)) => "sql error".into(),
        Err(Fail::Store(e)) => format!("{e:?}"),
        Err(Fail::RolledBack) => "rolled back".into(),
        Err(Fail::Limit) => "limit".into(),
        Err(Fail::Closed) => "closed".into(),
        Err(Fail::NoConn) => "no connection".into(),
    }
}

#[test]
fn sql_transactions() {
    let m = Machine::new(450, 5);
    let mut db = Sql::create(Sim(m.clone()), 100).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (db.connect(), db.connect());
    let mut say = |c, sql, want: &str| assert_eq!(ask(&mut db, c, sql), want, "{sql}");
    say(2, "SELECT 1", "no connection");
    say(a, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)", "done");
    say(a, "INSERT INTO t VALUES (1, 'one'), (2, 'two')", "2");
    say(a, "nonsense", "sql error");
    say(a, "COMMIT", "sql error");
    // a transaction is seen by the others when it commits, and an error in it undoes one statement
    say(a, "BEGIN", "done");
    say(a, "BEGIN", "sql error");
    say(a, "INSERT INTO t VALUES (3, 'three')", "1");
    say(a, "INSERT INTO t VALUES (4, 'four'), (1, 'again')", "sql error");
    say(a, "SELECT id FROM t ORDER BY id", "1;2;3");
    say(b, "SELECT id FROM t ORDER BY id", "1;2");
    say(a, "COMMIT", "done");
    say(b, "SELECT id FROM t ORDER BY id", "1;2;3");
    say(a, "BEGIN", "done");
    say(a, "DELETE FROM t", "3");
    say(a, "ROLLBACK", "done");
    // a snapshot, and the second of two writers
    say(a, "BEGIN", "done");
    say(b, "BEGIN", "done");
    say(a, "SELECT v FROM t WHERE id = 1", "one");
    say(b, "UPDATE t SET v = 'uno' WHERE id = 1", "1");
    say(b, "COMMIT", "done");
    say(a, "SELECT v FROM t WHERE id = 1", "one");
    say(a, "UPDATE t SET v = 'eins' WHERE id = 1", "1");
    say(a, "COMMIT", "Conflict");
    say(a, "SELECT v FROM t WHERE id = 1", "uno");
    // two writers of different rows, and two of one row that did not look at it: both commit
    say(a, "BEGIN", "done");
    say(b, "BEGIN", "done");
    say(a, "UPDATE t SET v = 'zwei' WHERE id = 2", "1");
    say(b, "UPDATE t SET v = 'drei' WHERE id = 3", "1");
    say(b, "UPDATE t SET v = v WHERE id = 2", "1");
    say(b, "COMMIT", "done");
    say(a, "COMMIT", "done");
    say(a, "SELECT id, v FROM t ORDER BY id", "1,uno;2,zwei;3,drei");
    // the answer of a statement counts, also when it is an error
    say(a, "BEGIN", "done");
    say(a, "INSERT INTO t VALUES (1, 'x')", "sql error");
    say(a, "INSERT INTO t VALUES (4, 'vier')", "1");
    say(b, "DELETE FROM t WHERE id = 1", "1");
    say(a, "COMMIT", "Conflict");
    say(b, "INSERT INTO t VALUES (1, 'uno')", "1");
    // a transaction whose every write was undone is one that only read
    say(a, "BEGIN", "done");
    say(b, "BEGIN", "done");
    say(a, "INSERT INTO t VALUES (5, 'five'), (1, 'x')", "sql error");
    say(b, "INSERT INTO t VALUES (6, 'six')", "1");
    say(b, "DELETE FROM t WHERE id = 1", "1");
    say(b, "INSERT INTO t VALUES (1, 'uno')", "1");
    say(b, "DELETE FROM t WHERE id = 6", "1");
    say(b, "COMMIT", "done");
    say(a, "COMMIT", "done");
    drop(db);
    let mut db = Sql::open(Sim(m.clone())).unwrap_or_else(|e| panic!("{:?}", e.why));
    let c = db.connect();
    assert_eq!(ask(&mut db, c, "SELECT id, v FROM t ORDER BY id"), "1,uno;2,zwei;3,drei");
}

/// Who only read never conflicts, whatever the others did meanwhile, also when a statement of it failed.
#[test]
fn a_reader_never_conflicts() {
    let mut db = Sql::create(Sim(Machine::new(301, 6)), 100).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (db.connect(), db.connect());
    let mut say = |c, sql, want: &str| assert_eq!(ask(&mut db, c, sql), want, "{sql}");
    say(a, "CREATE TABLE t (id INT PRIMARY KEY, n INT)", "done");
    say(a, "INSERT INTO t VALUES (1, 1)", "1");
    say(a, "BEGIN", "done");
    say(a, "SELECT n FROM t", "1");
    say(a, "INSERT INTO t VALUES (1, 2)", "sql error");
    say(b, "UPDATE t SET n = 2", "1");
    say(b, "UPDATE t SET id = 5", "1");
    say(a, "SELECT n FROM t", "1");
    say(a, "COMMIT", "done");
    say(a, "SELECT n FROM t", "2");
}

/// `dbkv::weight` is at least what the lists of a transaction take, and the limit is reached exactly there.
#[test]
fn what_a_transaction_keeps_is_limited() {
    use dbkv::weight::{CELL, HEAD};
    use std::mem::size_of;
    assert!(size_of::<Value>() <= CELL && size_of::<Vec<Value>>() <= CELL && size_of::<Vec<u8>>() <= CELL);
    // four times: a list that grows by doubling holds the old and the new one while it does
    assert!(4 * size_of::<dbkv::again::Again>() <= HEAD);

    let mut db = Sql::create(Sim(Machine::new(301, 7)), 100).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (db.connect(), db.connect());
    assert_eq!(ask(&mut db, a, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)"), "done");
    assert_eq!(ask(&mut db, a, "INSERT INTO t VALUES (1, 'one'), (2, 'three')"), "2");
    let text = "SELECT id, v FROM t";
    // the text, no parameters, two names, two rows of an integer and a string
    let one = HEAD + text.len() + CELL + (CELL + 2) + (CELL + 1) + 2 * 3 * CELL + 3 + 5;
    let write = "UPDATE t SET v = v WHERE id = 1";
    let two = 2 * one + HEAD + write.len() + CELL;
    for (limit, last) in [(two, "1"), (two - 1, "limit")] {
        assert!(db.set_limit(a, limit));
        assert_eq!(ask(&mut db, a, "BEGIN"), "done");
        assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        // not below what is kept already
        assert!(!db.set_limit(a, 2 * one - 1));
        assert_eq!(ask(&mut db, a, write), last);
        if last == "limit" {
            assert_eq!(ask(&mut db, a, text), "rolled back");
        }
        assert_eq!(ask(&mut db, a, "ROLLBACK"), "done");
        // one that only reads goes on past the limit and keeps nothing from then on; what others commit does not disturb it
        assert_eq!(ask(&mut db, a, "BEGIN"), "done");
        for _ in 0..9 {
            assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        }
        assert_eq!(ask(&mut db, b, write), "1");
        assert_eq!(ask(&mut db, a, "COMMIT"), "done");
        // but then it cannot write any more
        assert_eq!(ask(&mut db, a, "BEGIN"), "done");
        for _ in 0..3 {
            assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        }
        assert_eq!(ask(&mut db, a, write), "limit");
        assert_eq!(ask(&mut db, a, text), "rolled back");
        assert_eq!(ask(&mut db, a, "ROLLBACK"), "done");
        // nothing is kept outside a transaction, and each connection has its own limit
        assert!(db.set_limit(a, 0));
        assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        assert_eq!(ask(&mut db, a, write), "1");
        assert_eq!(ask(&mut db, a, "BEGIN"), "done");
        assert_eq!(ask(&mut db, a, text), "1,one;2,three");
        assert_eq!(ask(&mut db, a, "COMMIT"), "done");
        assert_eq!(ask(&mut db, b, "BEGIN"), "done");
        for _ in 0..9 {
            assert_eq!(ask(&mut db, b, text), "1,one;2,three");
        }
        assert_eq!(ask(&mut db, b, "COMMIT"), "done");
    }
    assert!(!db.set_limit(2, 1000));
}

/// The statement that would make an entry too long is refused, alone, in a transaction, and when a COMMIT runs it again; what
/// was too long for a moment inside a statement is no reason.
#[test]
fn too_big_is_said_of_the_statement() {
    let mut db = Sql::create(Sim(Machine::new(701, 7)), 200).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (db.connect(), db.connect());
    let long = "x".repeat(600);
    assert_eq!(ask(&mut db, a, "CREATE TABLE t (k TEXT PRIMARY KEY, v TEXT)"), "done");
    assert_eq!(ask(&mut db, a, "INSERT INTO t VALUES ('a', 'x')"), "1");
    let put = format!("INSERT INTO t VALUES ('{long}', 'y')");
    assert_eq!(ask(&mut db, a, &put), "TooBig");
    assert_eq!(ask(&mut db, a, "SELECT COUNT(*) FROM t"), "1");
    assert_eq!(ask(&mut db, a, "BEGIN"), "done");
    assert_eq!(ask(&mut db, a, &put), "TooBig");
    assert_eq!(ask(&mut db, a, "COMMIT"), "rolled back");
    // the review's case (U1): the COMMIT meets it
    assert_eq!(ask(&mut db, a, "BEGIN"), "done");
    assert_eq!(ask(&mut db, a, "UPDATE t SET k = v WHERE k = 'a'"), "1");
    assert_eq!(ask(&mut db, b, &format!("UPDATE t SET v = '{long}' WHERE k = 'a'")), "1");
    assert_eq!(ask(&mut db, a, "COMMIT"), "TooBig");
    assert_eq!(ask(&mut db, a, "SELECT k FROM t"), "a");
}

#[test]
fn sql_under_power_cuts() {
    transfers(Flushes::Two);
    transfers(Flushes::One);
}

fn transfers(k: Flushes) {
    let m = Machine::new(450, 11);
    let mut rng = Rng(77);
    let mut db = Sql::create_as(Sim(m.clone()), 100, k).unwrap_or_else(|e| panic!("{e:?}"));
    let mut c = db.connect();
    let mut now: Vec<i64> = vec![100; 8];
    assert_eq!(ask(&mut db, c, "CREATE TABLE acct (id INT PRIMARY KEY, bal INT)"), "done");
    for i in 0..8 {
        assert_eq!(ask(&mut db, c, &format!("INSERT INTO acct VALUES ({i}, 100)")), "1");
    }
    let list = |v: &[i64]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(";");
    let mut commits = 0;
    for _ in 0..40 {
        m.borrow_mut().fuse = Some(rng.below(120));
        // transfers, until the power goes
        let next = loop {
            let (x, y, n) = (rng.below(8) as usize, rng.below(8) as usize, rng.below(50) as i64);
            let mut next = now.clone();
            next[x] -= n;
            next[y] += n;
            let texts = [
                "BEGIN".to_string(),
                format!("UPDATE acct SET bal = bal - {n} WHERE id = {x}"),
                format!("UPDATE acct SET bal = bal + {n} WHERE id = {y}"),
                "COMMIT".to_string(),
            ];
            let bad = texts.iter().map(|t| ask(&mut db, c, t)).find(|r| r != "done" && r != "1");
            match bad.as_deref() {
                None => {
                    now = next;
                    commits += 1;
                }
                Some("Io") => {
                    assert_eq!(ask(&mut db, c, "SELECT id FROM acct"), "closed");
                    break next;
                }
                Some("Read") => {
                    assert_eq!(m.borrow().fuse, Some(0));
                    break now.clone();
                }
                Some(e) => panic!("{e}"),
            }
        };
        drop(db);
        m.borrow_mut().crash();
        db = Sql::open(Sim(m.clone())).unwrap_or_else(|e| panic!("{:?}", e.why));
        c = db.connect();
        let found = ask(&mut db, c, "SELECT bal FROM acct ORDER BY id");
        assert!(found == list(&now) || found == list(&next), "{found}");
        if found == list(&next) {
            now = next;
        }
        assert_eq!(ask(&mut db, c, "SELECT SUM(bal) FROM acct"), "800");
    }
    assert!(commits > 50, "{commits}");
}

/// Counts the flushes.
struct Counted(Sim, Rc<Cell<u32>>);

impl Disk for Counted {
    fn blocks(&self) -> u64 {
        self.0.blocks()
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.0.read(b)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0.write(b, data)
    }

    fn flush(&mut self) -> Result<(), IoError> {
        self.1.set(self.1.get() + 1);
        self.0.flush()
    }
}

#[test]
fn lazy_commits_share_a_flush() {
    let m = Machine::new(450, 3);
    let n = Rc::new(Cell::new(0));
    let mut db = create(Counted(Sim(m.clone()), n.clone()), 40).unwrap_or_else(|e| panic!("{e:?}"));
    let mut put = |db: &mut Db<_>, i: u8, sync: bool| {
        let t = db.begin().unwrap();
        db.write(t, vec![i], Some(vec![i; 10]));
        if sync { db.commit(t) } else { db.commit_lazy(t) }.unwrap();
    };
    put(&mut db, 0, true);
    let one = n.replace(0);
    for i in 1..=8 {
        put(&mut db, i, false);
    }
    assert_eq!((n.get(), db.count_waiting()), (0, 8));
    assert_eq!(contents(&mut db).unwrap().len(), 9);
    db.sync().unwrap();
    assert!(n.get() <= one, "{} {one}", n.get());
    assert_eq!(db.count_waiting(), 0);
    n.set(0);
    db.sync().unwrap();
    assert_eq!(n.get(), 0);
    // what waits is lost together
    put(&mut db, 20, false);
    put(&mut db, 21, false);
    drop(db);
    m.borrow_mut().crash();
    let mut db = open(Sim(m.clone())).unwrap_or_else(|e| panic!("{:?}", e.why));
    assert_eq!(contents(&mut db).unwrap().len(), 9);
    // more than the log takes: it syncs by itself, and keeps an order
    for i in 0..200u8 {
        let t = db.begin().unwrap();
        db.write(t, vec![100, i], Some(vec![i; 900]));
        db.commit_lazy(t).unwrap();
        assert!(db.count_waiting() < 100);
    }
    drop(db);
    m.borrow_mut().crash();
    let mut db = open(Sim(m.clone())).unwrap_or_else(|e| panic!("{:?}", e.why));
    let left = contents(&mut db).unwrap().len() - 9;
    assert!(100 < left && left < 200, "{left}");
    assert!((0..left as u8).all(|i| contents(&mut db).unwrap().contains_key(&vec![100, i])));
}
