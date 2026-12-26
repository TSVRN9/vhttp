//! `dbkv::copy` and the files around it, as compiled. The proofs say what a copy is; here it runs, on devices that lose power and on real files.
use db_cli::backup::{backup, compact, compact_with, Backup};
use db_cli::files::{self, Size};
use db_cli::sim::{Rng, Sim};
use db_disk_file::FileDisk;
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::api::{Database, Error};
use dbkv::copy::{copy_all, Content, Flushes, Snap, Stop};
use dbkv::session::Fail;
use dbpager::vol::blocks_for;
use dbspec::seams::DbError;
use std::path::{Path, PathBuf};

type Rows = Vec<(Vec<u8>, Vec<u8>)>;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("db-backup-{}-{name}", std::process::id()));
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

fn sim(log: u64, pages: u64, seed: u64) -> Sim {
    Sim::new(blocks_for(log, pages) as usize, seed)
}

fn all<D: db_disk::disk::Disk>(db: &mut Database<D>) -> Rows {
    let t = db.begin().unwrap();
    let r = db.scan(t, b"", None).unwrap();
    db.abort(t).unwrap();
    r
}

/// A few random puts and deletes, now and then a long value.
fn write<D: db_disk::disk::Disk>(db: &mut Database<D>, rng: &mut Rng, n: u64) {
    let t = db.begin().unwrap();
    for _ in 0..n {
        let k = format!("k{:05}", rng.below(3000));
        if rng.one_in(4) {
            db.delete(t, k.as_bytes()).unwrap();
        } else {
            let len = if rng.one_in(50) { rng.below(20000) } else { rng.below(300) };
            db.put(t, k.as_bytes(), &vec![rng.below(256) as u8; len as usize]).unwrap();
        }
    }
    db.commit_lazy(t).unwrap();
}

fn source(seed: u64) -> (Database<Sim>, Rng) {
    source_as(seed, Flushes::Two)
}

fn source_as(seed: u64, k: Flushes) -> (Database<Sim>, Rng) {
    let mut rng = Rng::new(seed);
    let mut db = Database::create_as(sim(200, 4000, seed), 200, Content::Pairs, k).ok().unwrap();
    for _ in 0..60 {
        write(&mut db, &mut rng, 40);
    }
    (db, rng)
}

#[test]
fn a_copy_while_writers_go_on() {
    let (mut db, mut rng) = source(1);
    let want = all(&mut db);
    let s = Snap::begin(&mut db).unwrap();
    // a log so short that a step does not fit it
    let mut to = s.copier(sim(60, 4000, 2), 60).unwrap();
    let mut steps = 0;
    while !s.step(&mut db, &mut to, 200).unwrap() {
        write(&mut db, &mut rng, 40);
        steps += 1;
    }
    s.end(&mut db).unwrap();
    assert!(steps > 3);
    assert_ne!(all(&mut db), want);
    let Ok(mut to) = to.finish() else { panic!() };
    assert_eq!(all(&mut to), want);
}

#[test]
fn a_snapshot_that_ended_is_no_source() {
    let (mut db, _) = source(3);
    let s = Snap::begin(&mut db).unwrap();
    let mut to = s.copier(sim(60, 4000, 2), 60).unwrap();
    assert_eq!(s.step(&mut db, &mut to, 10), Ok(false));
    let (mut other, _) = source(4);
    assert_eq!(s.step(&mut other, &mut to, 10), Err(Stop::Source(Error::NoTxn)));
    assert_eq!(s.step(&mut db, &mut to, 10), Ok(false));
    // half a copy is not given back as one
    assert!(to.finish().is_err());
}

/// After a power cut the device of the copy holds a beginning of the snapshot, at least what the finished steps stored.
#[test]
fn power_cuts_of_the_destination() {
    cut_short(Flushes::Two);
    cut_short(Flushes::One);
}

fn cut_short(k: Flushes) {
    let (mut db, mut rng) = source_as(5, k);
    let want = all(&mut db);
    let mut cut = 0;
    for seed in 1..=60 {
        let dev = sim(60, 4000, seed);
        let s = Snap::begin(&mut db).unwrap();
        let mut to = s.copier(dev.clone(), 60).unwrap();
        dev.set_fuse(Some(1 + rng.below(700)));
        let (mut done, mut from) = (0, vec![]);
        let r = loop {
            match s.step(&mut db, &mut to, 100) {
                Ok(false) => {
                    let c = s.rows(&mut db, &from, 100).unwrap();
                    done += c.rows.len();
                    from = c.next.unwrap();
                }
                r => break r,
            }
        };
        s.end(&mut db).unwrap();
        // the machine of the copy lost power, the source goes on
        drop(to);
        dev.crash();
        let got = all(&mut Database::open(dev).ok().unwrap());
        assert!(got[..] == want[..got.len()] && got.len() >= done);
        match r {
            Ok(_) => assert_eq!(got.len(), want.len()),
            Err(e) => {
                assert_eq!(e, Stop::Dest(Error::Io));
                cut += 1;
            }
        }
    }
    assert!(cut > 10, "{cut}");
    assert_eq!(all(&mut db), want);
}

#[test]
fn a_destination_too_small_says_so() {
    let (mut db, _) = source(6);
    let want = all(&mut db);
    assert_eq!(copy_all(&mut db, sim(60, 50, 1), 60, 100).err(), Some(Stop::Dest(Error::Full)));
    // a log for no more than a few pages, and values of five
    assert_eq!(copy_all(&mut db, sim(5, 4000, 1), 5, 100).err(), Some(Stop::Dest(Error::TooBig)));
    assert_eq!(all(&mut copy_all(&mut db, sim(60, 4000, 1), 60, 0).ok().unwrap()), want);
}

/// The other side fails: nothing of the copy is lost, and the step can be tried again.
#[test]
fn a_read_that_fails_is_the_sources() {
    let dev = sim(200, 4000, 7);
    let mut db = Database::create(dev.clone(), 200).ok().unwrap();
    for _ in 0..80 {
        write(&mut db, &mut Rng::new(8), 40);
    }
    db.sync().unwrap();
    drop(db);
    let mut db = Database::open(dev.clone()).ok().unwrap();
    let want = all(&mut db);
    drop(db);
    let mut db = Database::open(dev.clone()).ok().unwrap();
    let s = Snap::begin(&mut db).unwrap();
    let mut to = s.copier(sim(60, 4000, 2), 60).unwrap();
    dev.set_bad_reads(Some(3));
    loop {
        match s.step(&mut db, &mut to, 50) {
            Ok(true) => break,
            Ok(false) => {}
            Err(e) => assert!(matches!(e, Stop::Source(Error::Read(_))), "{e:?}"),
        }
    }
    let Ok(mut to) = to.finish() else { panic!() };
    assert_eq!(all(&mut to), want);
}

fn len(p: &Path) -> u64 {
    std::fs::metadata(p).unwrap().len()
}

#[test]
fn compaction_after_deletes() {
    let d = Dir::new("compact");
    let p = d.at("db");
    let size = Size { log: 256, pages: 6000 };
    let (mut db, _) = files::create_with(&p, size, |dev, log| Database::create(dev, log).map_err(|e| format!("{e:?}"))).unwrap();
    for part in 0..20u32 {
        let t = db.begin().unwrap();
        for i in 0..500 {
            db.put(t, &(part * 500 + i).to_be_bytes(), &[part as u8; 700]).unwrap();
        }
        db.commit(t).unwrap();
    }
    for part in 0..20u32 {
        let t = db.begin().unwrap();
        for i in (part * 500..(part + 1) * 500).filter(|i| i % 10 != 0) {
            db.delete(t, &i.to_be_bytes()).unwrap();
        }
        db.commit(t).unwrap();
    }
    let want = all(&mut db);
    assert!(compact(&p).is_err(), "in use");
    drop(db);
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&p, PermissionsExt::from_mode(0o600)).unwrap();
    let (a, b) = compact(&p).unwrap();
    assert!(b < a / 2 && b == len(&p), "{a} {b}");
    assert_eq!(std::fs::metadata(&p).unwrap().permissions().mode() & 0o777, 0o600);
    assert_eq!(all(&mut Database::open(FileDisk::open(&p).unwrap()).ok().unwrap()), want);
    // nothing more to win, and no file left over
    assert_eq!(compact(&p).unwrap(), (b, b));
    assert_eq!(std::fs::read_dir(&d.0).unwrap().count(), 1);
}

#[test]
fn a_backup_of_tables_while_statements_run() {
    let d = Dir::new("sql");
    let (p, q) = (d.at("db"), d.at("copy"));
    let (mut db, _) = files::create(&p, Size { log: 256, pages: 2000 }).unwrap();
    let (c, b) = (db.connect(), db.connect());
    let run = |db: &mut files::FileSql, s: &str| db.run(c, s.as_bytes(), &vec![]).ok().unwrap();
    run(&mut db, "CREATE TABLE t (a INT PRIMARY KEY, b TEXT)");
    run(&mut db, "CREATE INDEX i ON t (b)");
    for i in 0..300 {
        run(&mut db, &format!("INSERT INTO t VALUES ({i}, 'x{}')", i % 7));
    }
    let mut src = (&mut db, b);
    let mut copy = Backup::begin(&mut src, &p).unwrap();
    let mut i = 0;
    while !copy.step(&mut src, &p, &q, 50).unwrap() {
        run(src.0, &format!("DELETE FROM t WHERE a = {i}"));
        assert!(!q.exists(), "it has no name before it is whole");
        i += 1;
    }
    assert!(i > 10);
    let (draft, to) = copy.end(&mut src).unwrap();
    draft.publish().unwrap();
    drop(to);
    assert!(backup(&mut (&mut db, b), &p, &q).is_err(), "it does not replace");
    let (mut to, _) = files::open(&q, true).unwrap();
    let c = to.connect();
    for (sql, n) in [("SELECT COUNT(*) FROM t", 300), ("SELECT COUNT(*) FROM t WHERE b = 'x3'", 43)] {
        let Ok(Out::Rows(_, r)) = to.run(c, sql.as_bytes(), &vec![]) else { panic!() };
        assert!(matches!(r[0][0], Val::Int(m) if m == n), "{sql}");
    }
}

#[test]
fn a_file_from_many_threads() {
    let d = Dir::new("threads");
    let (p, q) = (d.at("db"), d.at("copy"));
    let size = Size { log: 256, pages: 2000 };
    drop(files::create_with(&p, size, |dev, log| Database::create(dev, log).map_err(|e| format!("{e:?}"))).unwrap());
    let mut db = db_guard::Db::new(Database::open(FileDisk::open(&p).unwrap()).ok().unwrap()).unwrap();
    let put = |db: &db_guard::Db<_>, i: u32| {
        let mut t = db.begin().unwrap();
        t.put(&i.to_be_bytes(), &[7; 300]).unwrap();
        t.commit().unwrap();
    };
    (0..500).for_each(|i| put(&db, i));
    let stop = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        let (other, stop) = (db.clone(), &stop);
        s.spawn(move || (500..).take_while(|_| !stop.load(std::sync::atomic::Ordering::SeqCst)).for_each(|i| put(&other, i % 5000)));
        let r = backup(&mut db, &p, &q);
        stop.store(true, std::sync::atomic::Ordering::SeqCst);
        r.unwrap();
    });
    let got = all(&mut Database::open(FileDisk::open(&q).unwrap()).ok().unwrap());
    // the writer goes up from 500: a state has all keys up to one
    assert!(got.len() >= 500 && got.iter().zip(0u32..).all(|((k, _), i)| k[..] == i.to_be_bytes()));
}

/// A transaction that the log is too short for goes through after `compact_with`.
#[test]
fn a_longer_log() {
    let d = Dir::new("log");
    let p = d.at("a.db");
    let (mut db, _) = files::create(&p, Size { log: 64, pages: 2000 }).unwrap();
    let c = db.connect();
    assert!(db.run(c, b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    for i in 0..60 {
        assert!(db.run(c, b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; 5000])]).is_ok());
    }
    assert!(matches!(db.run(c, b"DELETE FROM t", &vec![]), Err(Fail::Store(DbError::TooBig))));
    drop(db);
    assert!(compact_with(&p, 0).is_err() && compact_with(&p, u64::MAX).is_err());
    compact_with(&p, 512).unwrap();
    let (mut db, _) = files::open(&p, true).unwrap();
    let c = db.connect();
    assert!(matches!(db.run(c, b"SELECT id FROM t", &vec![]), Ok(Out::Rows(_, r)) if r.len() == 60));
    assert!(db.run(c, b"DELETE FROM t", &vec![]).is_ok());
}
