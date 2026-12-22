//! The compiled database under power cuts at random device operations: after every one, opening it finds each acknowledged
//! commit, and the unacknowledged one whole or not at all. And once on real files. The proofs carry the guarantee.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk_file::FileDisk;
use db_query::exec::Out;
use db_query::map::OrderedMap;
use db_query::val::{Val, Value};
use db_txn::db::TxnDb;
use dbkv::db::{create, open, Db};
use dbkv::session::{Fail, Sql};
use dbkv::sql::SqlMap;
use dbspec::seams::DbError;
use std::cell::RefCell;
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

/// A machine with two devices and one power supply.
struct Machine {
    /// What is durable, and the writes since, by device.
    solid: [Vec<Vec<u8>>; 2],
    since: [Vec<(usize, Vec<u8>)>; 2],
    /// Device operations until the power goes.
    fuse: Option<u64>,
    ops: u64,
    rng: Rng,
}

impl Machine {
    fn new(log: usize, file: usize, seed: u64) -> Rc<RefCell<Machine>> {
        let solid = [vec![vec![0; BLOCK]; log], vec![vec![0; BLOCK]; file]];
        Rc::new(RefCell::new(Machine { solid, since: [vec![], vec![]], fuse: None, ops: 0, rng: Rng(seed) }))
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

    /// Power back on: each unflushed write reached the medium wholly, not at all, or in a random subset of its bytes.
    fn crash(&mut self) {
        for d in 0..2 {
            for (b, data) in std::mem::take(&mut self.since[d]) {
                match self.rng.below(3) {
                    0 => self.solid[d][b] = data,
                    1 => (),
                    _ => {
                        for i in 0..BLOCK {
                            if self.rng.below(2) == 0 {
                                self.solid[d][b][i] = data[i];
                            }
                        }
                    }
                }
            }
        }
        self.fuse = None;
    }
}

struct Sim(Rc<RefCell<Machine>>, usize);

impl Disk for Sim {
    fn blocks(&self) -> u64 {
        self.0.borrow().solid[self.1].len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let m = self.0.borrow();
        if m.fuse == Some(0) {
            return Err(IoError);
        }
        let last = m.since[self.1].iter().rev().find(|w| w.0 == b as usize);
        Ok(last.map_or_else(|| m.solid[self.1][b as usize].clone(), |w| w.1.clone()))
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let mut m = self.0.borrow_mut();
        let r = m.tick();
        // the write that fails may still land
        m.since[self.1].push((b as usize, data.to_vec()));
        r
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let mut m = self.0.borrow_mut();
        m.tick()?;
        for (b, data) in std::mem::take(&mut m.since[self.1]) {
            m.solid[self.1][b] = data;
        }
        Ok(())
    }
}

fn sims(m: &Rc<RefCell<Machine>>) -> (Sim, Sim) {
    (Sim(m.clone(), 0), Sim(m.clone(), 1))
}

fn contents<L: Disk, P: Disk>(db: &mut Db<L, P>) -> Result<Model, DbError> {
    let t = db.begin()?;
    let all = db.scan(t, b"", None);
    db.abort(t);
    Ok(all?.into_iter().collect())
}

/// Random writes into transaction `t` and into the model.
fn fill<L: Disk, P: Disk>(db: &mut Db<L, P>, t: u64, m: &mut Model, rng: &mut Rng) {
    for _ in 0..1 + rng.below(12) {
        let k = format!("k{}", rng.below(150)).into_bytes();
        if rng.below(3) == 0 {
            db.write(t, k.clone(), None);
            m.remove(&k);
        } else {
            let v = vec![rng.below(256) as u8; rng.below(700) as usize];
            db.write(t, k.clone(), Some(v.clone()));
            m.insert(k, v);
        }
    }
}

fn soak(seed: u64) {
    let m = Machine::new(100, 400, seed);
    let mut rng = Rng(seed * 7919 + 1);
    let (l, f) = sims(&m);
    let mut db = create(l, f).unwrap_or_else(|e| panic!("create: {e:?}"));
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
                Err(DbError::Read) => {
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
                m.borrow_mut().fuse = Some(rng.below(20));
            }
            let (l, f) = sims(&m);
            if let Ok(d) = open(l, f) {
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
            s.spawn(move || soak(seed));
        }
    });
}

#[test]
fn conflicts_and_the_query_map() {
    let m = Machine::new(100, 100, 5);
    let (l, f) = sims(&m);
    let mut db = create(l, f).unwrap_or_else(|e| panic!("{e:?}"));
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
    db.write(t, b"big".to_vec(), Some(vec![0; 5000]));
    assert!(matches!(db.commit(t), Err(DbError::TooBig)));
    assert_eq!(contents(&mut db).unwrap().len(), 1);
}

#[test]
fn files() {
    let dir = std::env::temp_dir().join(format!("dbkv-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let (l, p) = (dir.join("log"), dir.join("pages"));
    let mut db: TxnDb<_> = create(FileDisk::create(&l, 100).unwrap(), FileDisk::create(&p, 200).unwrap()).unwrap_or_else(|e| panic!("{e:?}"));
    let mut now = Model::new();
    let mut rng = Rng(9);
    for _ in 0..3 {
        for _ in 0..20 {
            let t = db.begin().unwrap();
            fill(&mut db, t, &mut now, &mut rng);
            db.commit(t).unwrap();
        }
        drop(db);
        db = open(FileDisk::open(&l).unwrap(), FileDisk::open(&p).unwrap()).unwrap_or_else(|e| panic!("{:?}", e.err));
        assert_eq!(contents(&mut db).unwrap(), now);
    }
    drop(db);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// The answer as text.
fn ask<L: Disk, P: Disk>(db: &mut Sql<L, P>, c: usize, sql: &str) -> String {
    match db.run(c, sql.as_bytes(), &vec![]) {
        Ok(Out::Done) => "done".into(),
        Ok(Out::Count(n)) => format!("{n}"),
        Ok(Out::Rows(_, rows)) => {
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
        Err(Fail::Closed) => "closed".into(),
        Err(Fail::NoConn) => "no connection".into(),
    }
}

#[test]
fn sql_transactions() {
    let m = Machine::new(100, 200, 5);
    let (l, f) = sims(&m);
    let mut db = Sql::create(l, f).unwrap_or_else(|e| panic!("{e:?}"));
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
    drop(db);
    let (l, f) = sims(&m);
    let mut db = Sql::open(l, f).unwrap_or_else(|e| panic!("{:?}", e.err));
    let c = db.connect();
    assert_eq!(ask(&mut db, c, "SELECT id, v FROM t ORDER BY id"), "1,uno;2,two;3,three");
}

#[test]
fn sql_under_power_cuts() {
    let m = Machine::new(100, 200, 11);
    let mut rng = Rng(77);
    let (l, f) = sims(&m);
    let mut db = Sql::create(l, f).unwrap_or_else(|e| panic!("{e:?}"));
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
        let (l, f) = sims(&m);
        db = Sql::open(l, f).unwrap_or_else(|e| panic!("{:?}", e.err));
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
